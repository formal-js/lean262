module

public import Ecma262.Runtime.Tail.Resources.BranchStore

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Branch
open InvariantAudit.Callable (context)
open Effects (released)
open CallableAudit (finish)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {h f : Heap} {r : Realm} {fn g obj : ObjectId} {s : FunctionSlots}
    {id : EnvId} {δ : Dispatch} {n : Nat} {out : Outcome Value}

def count (n : Nat) : Value := .bigint n
def readX : Evaluation := do return .ref (← resolveBinding keyX true)
def readF : Evaluation := do return .ref (← resolveBinding keyF true)
def sub (r : Realm) : Evaluation := do
  return .value (← binaryExpression r readX .sub (.done (.value (.bigint 1))))
def args (r : Realm) := argumentListEvaluation r [.single (sub r)]
def recur (r : Realm) := CallAudit.evaluate r true true readF (args r)
def body (r : Realm) :=
  returnStatement r (some (do return .value (← conditional r readX (recur r) readX)))

def invokeAt (fn : ObjectId) (n : Nat) := Runtime.invoke fn (.call .undefined [count n])

structure Entered (h : Heap) (r : Realm) (fn : ObjectId) (s : FunctionSlots)
    (id : EnvId) (n : Nat) : Prop extends Linked h r fn s where
  here : h.contexts.head? = some (context r fn s id)
  localRecord : h.envs id = some (.function (filled fn s (count n)))

theorem entered (link : Linked h r fn s) (room : Space h id g obj) (n : Nat) :
    Entered (ready h r fn s id g obj (count n)) r fn s id n :=
  ⟨link.more room _,rfl,EnvironmentRecords.at_store⟩

theorem Entered.read (site : Entered h r fn s id n) :
    Runs δ h (evalValue r readX) h (.ok (count n)) := by
  have resolve : Runs δ h (resolveBinding keyX true) h (.ok ⟨.binding id keyX,true⟩) :=
    EnvironmentRecords.resolve_iff.mpr
      ⟨_,_,site.here,rfl,.found site.localRecord .done⟩
  have read : Runs δ h (getBindingValue id keyX true) h (.ok (count n)) :=
    Conventions.repeat_iff.mpr (.stop (.step (.readEnv site.localRecord) (.step .resolve .done)))
  have ref : Runs δ h readX h (.ok (.ref ⟨.binding id keyX,true⟩)) := resolve.bind_normal .done
  have pair : Runs δ h (readOperand r (.ref ⟨.binding id keyX,true⟩)) h
      (.ok (count n,.ref ⟨.binding id keyX,true⟩)) := read.bind_normal .done
  exact ref.bind_normal (pair.bind_normal .done)

def reference (s : FunctionSlots) : Operand := .ref ⟨.binding s.scope keyF,true⟩

theorem Entered.select (site : Entered h r fn s id n) :
    Runs δ h readF h (.ok (reference s)) ∧
    Runs δ h (readOperand r (reference s)) h (.ok (.object fn,reference s)) ∧
    Runs δ h (callReceiver (reference s)) h (.ok .undefined) := by
  have resolve : Runs δ h (resolveBinding keyF true) h (.ok ⟨.binding s.scope keyF,true⟩) :=
    EnvironmentRecords.resolve_iff.mpr
      ⟨_,_,site.here,rfl,.outer site.localRecord .done (.found site.recursive .done)⟩
  have read : Runs δ h (getBindingValue s.scope keyF true) h (.ok (.object fn)) :=
    Conventions.repeat_iff.mpr (.stop (.step (.readEnv site.recursive) (.step .resolve .done)))
  exact ⟨resolve.bind_normal .done,read.bind_normal .done,.step (.readEnv site.recursive) .done⟩

theorem subtraction (r : Realm) (n : Nat) :
    binaryResult r (count (n+1)) .sub (.bigint 1) = .done (count n) := by
  change Program.done (.bigint (((n+1 : Nat) : Int)-1) : Value) = _
  rw [show ((n+1 : Nat) : Int)-1=(n : Int) by omega]
  rfl

theorem Entered.argument (site : Entered h r fn s id (n+1)) :
    Runs δ h (args r) h (.ok [count n]) := by
  have decrement : Runs δ h (binaryExpression r readX .sub (.done (.value (.bigint 1))))
      h (.ok (count n)) := by
    refine (site.read (δ := δ)).bind_normal ?_
    change Runs _ _ (binaryResult r (count (n+1)) .sub (.bigint 1)) _ _
    rw [subtraction]
    exact .done
  have result : Runs δ h (evalValue r (sub r)) h (.ok (count n)) := by
    simp only [evalValue,sub,Bind.bind,Program.bind_assoc]
    exact decrement.bind_normal .done
  simp only [args,argumentListEvaluation,List.forIn_cons,List.forIn_nil,Bind.bind,
    Program.bind_assoc]
  exact result.bind_normal .done

theorem result (r : Realm) :
    finish (body r) = conditional r readX (recur r) readX := by
  simp only [finish,body,returnStatement,evalValue,Bind.bind,Program.bind_assoc]
  exact JSON.LiteralEvaluation.bind_done _

theorem Entered.stop (site : Entered h r fn s id 0) :
    Runs δ h (finish (body r)) h (.ok (count 0)) := by
  rw [result]
  exact (site.read (δ := δ)).bind_normal site.read

theorem Entered.recurse (site : Entered h r fn s id (n+1))
    (rest : Runs δ (released h) (invokeAt fn n) f out) (ok : out = .ok value) :
    Runs δ h (finish (body r)) f out := by
  subst out
  obtain ⟨read,operand,receiver⟩ := site.select (δ := δ)
  obtain ⟨c,live,_,_,yes⟩ := site.live
  have test : Runs δ h (isCallable (.object fn)) h (.ok true) := by
    rw [← yes]
    exact .step (.read live) .done
  have release : Runs δ h prepareForTailCall (released h) (.ok ()) :=
    Effects.release_iff.mpr ⟨rfl,rfl⟩
  have actual : Runs δ (released h) (call (.object fn) .undefined [count n]) f (.ok value) := by
    have present : (released h).objects fn = some c := live
    simp only [call,Bind.bind,CollectionKeys.Methods.read_at present,yes,ite_true]
    exact rest
  have nested : Runs δ h (evaluateCall (.object fn) (reference s) (args r) true) f
      (.ok value) :=
    receiver.bind_normal (site.argument.bind_normal (test.bind_normal (release.bind_normal actual)))
  have evaluated : Runs δ h (recur r) f (.ok (.value value)) :=
    read.bind_normal (operand.bind_normal (nested.bind_normal .done))
  rw [result]
  exact (site.read (δ := δ)).bind_normal (evaluated.bind_normal .done)

end Ecma262.Runtime.Tail.Resources.Branch
