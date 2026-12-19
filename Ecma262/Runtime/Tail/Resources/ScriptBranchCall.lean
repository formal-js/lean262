module

public import Ecma262.Runtime.Tail.Resources.ScriptBranchActivation

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.ScriptBranch
open Branch (keyF keyX count Next Compiled Space ready filled stage reference target exit enter
  readX readF sub args body invokeAt recur)
open Lexical (Room atStack short)
open CallableAudit (frame finish)
open InvariantAudit.Callable (context)
open Effects (released Request)
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {h f : Heap} {r : Realm} {s : FunctionSlots} {fn g obj : ObjectId}
  {id : EnvId} {m n k i : Nat} {t : OrdinaryFunctionSyntax} {δ : Dispatch}
  {host : Host} {policy : Option Sort.Policy}
local notation "machine" => ecmaDispatch r {} host policy

theorem Lookup.actual (site : Lookup δ h r s fn n) :
    Runs δ h (inputArgs r) h (.ok [count n]) := by
  simp only [inputArgs,argumentListEvaluation,List.forIn_cons,List.forIn_nil,Bind.bind,
    Program.bind_assoc]
  exact site.x.bind_normal .done

theorem Lookup.decrement (site : Lookup δ h r s fn (n+1)) :
    Runs δ h (args r) h (.ok [count n]) := by
  have decrement : Runs δ h (binaryExpression r readX .sub (.done (.value (.bigint 1))))
      h (.ok (count n)) := by
    refine site.x.bind_normal ?_
    change Runs _ _ (binaryResult r (count (n+1)) .sub (.bigint 1)) _ _
    rw [Branch.subtraction]
    exact .done
  have result : Runs δ h (evalValue r (sub r)) h (.ok (count n)) := by
    simp only [evalValue,sub,Bind.bind,Program.bind_assoc]
    exact decrement.bind_normal .done
  simp only [args,argumentListEvaluation,List.forIn_cons,List.forIn_nil,Bind.bind,
    Program.bind_assoc]
  exact result.bind_normal .done

/-- Dispatch the actual first (non-tail) or subsequent (tail) calls.
Only the latter releases a context before the second IsCallable. -/
theorem Lookup.invoke (site : Lookup δ h r s fn n) (link : Global h r s fn i m)
    (tail : Bool) {arguments : Arguments} {actual : List Value} {answer : Value}
    (params : Runs δ h arguments h (.ok actual))
    (work : Runs δ (if tail then released h else h)
      (Runtime.invoke fn (.call .undefined actual)) f (.ok answer)) :
    Runs δ h (CallAudit.evaluate r true tail readF arguments) f (.ok (.value answer)) := by
  obtain ⟨c,live,_,_,yes⟩ := link.live
  let start := if tail then released h else h
  have present : start.objects fn = some c := by cases tail <;> exact live
  have call : Runs δ start (Runtime.call (.object fn) .undefined actual) f (.ok answer) := by
    simp only [Runtime.call,Bind.bind,CollectionKeys.Methods.read_at present,yes,ite_true]
    exact work
  have nested : Runs δ h (evaluateCall (.object fn) (reference s) arguments tail) f
      (.ok answer) := by
    refine site.receiver.bind_normal (params.bind_normal (site.callable.bind_normal ?_))
    cases tail
    · exact call
    · have release : Runs δ h prepareForTailCall (released h) (.ok ()) :=
        Effects.release_iff.mpr ⟨rfl,rfl⟩
      exact release.bind_normal call
  exact site.name.bind_normal (site.value.bind_normal (nested.bind_normal .done))

theorem Lookup.tail (site : Lookup δ h r s fn (n+1)) (link : Global h r s fn i m)
    (work : Runs δ (released h) (invokeAt fn n) f (.ok (count 0))) :
    Runs δ h (finish (body r)) f (.ok (count 0)) := by
  rw [Branch.result]
  exact site.x.bind_normal ((site.invoke link true site.decrement work).bind_normal .done)

theorem Lookup.done (site : Lookup δ h r s fn 0) :
    Runs δ h (finish (body r)) h (.ok (count 0)) := by
  rw [Branch.result]
  exact site.x.bind_normal site.x

theorem Lookup.next (site : Lookup δ h r s fn (n+1)) (link : Global h r s fn i m) :
    Runs δ h (exit r) (released h) (.ok (.inl (target fn n))) := by
  have release : Runs δ h prepareForTailCall (released h) (.ok ()) :=
    Effects.release_iff.mpr ⟨rfl,rfl⟩
  have check : Runs δ (released h) (Request.select ⟨.object fn,.undefined,[count n]⟩)
      (released h) (.ok (target fn n)) := by
    obtain ⟨c,live,_,_,yes⟩ := link.live
    have seen : (released h).objects fn = some c := live
    simp only [Request.select,Bind.bind,CollectionKeys.Methods.read_at seen,yes,ite_true]
    exact .done
  exact site.x.bind_normal (site.name.bind_normal (site.value.bind_normal
    (site.receiver.bind_normal (site.decrement.bind_normal (site.callable.bind_normal
      (release.bind_normal (check.bind_normal .done)))))))

theorem Global.bounded_step (link : Global h r s fn i m) (cert : Compiled {} r s)
    (room : Space h id g obj)
    (branch : Runs machine (stage h r fn s id g obj n) (exit r) f ans) :
    Runs machine h (enter r s (target fn n)) f ans := by
  have skip (ctx : ExecutionContext) :
      ordinaryCallBindThis ctx s.thisMode .undefined = .done () := by
    rw [cert.shape.lexical];rfl
  let fresh := EnvironmentRecords.store h id (.function (Branch.raw fn s))
  have prep : Runs machine h (prepareForOrdinaryCall r fn s none) fresh (.ok (context r fn s id)) :=
    .step (.newEnv room.env) .done
  have push : Runs machine fresh (Effects.push .bounded (context r fn s id))
      (frame (short h) r fn s id) (.ok ()) := (Effects.push_iff _ _).mpr ⟨rfl,rfl⟩
  have make := Branch.setup (initial := r) (opts := {}) (host := host) (policy := policy)
    (fn := fn) (v := count n) cert.shape (link.stack (inheritedFrame h.contexts)).intrinsic
    (room.stack (inheritedFrame h.contexts)) (body r)
  simp only [enter,target,skip]
  exact prep.bind_normal (push.bind_normal (make.bind_normal branch))

theorem Global.ordinary_step (link : Global h r s fn i m) (cert : Compiled {} r s)
    (room : Space h id g obj)
    (branch : Runs machine (ready h r fn s id g obj (count n)) (finish (body r)) f (.ok answer)) :
    Runs machine h (invokeAt fn n) (atStack f h.contexts) (.ok answer) := by
  obtain ⟨c,live,tag,home,_⟩ := link.live
  rw [invokeAt,StringInstances.invoke_iff live
    (InvariantAudit.Callable.call_dispatch tag home cert.translated _ _ _)]
  refine .step (.newEnv room.env) ?_
  have skip (ctx : ExecutionContext) :
      ordinaryCallBindThis ctx s.thisMode .undefined = .done () := by
    rw [cert.shape.lexical];rfl
  simp only [Program.bind,cert.shape.ordinary,Bool.false_eq_true,↓reduceIte,skip]
  refine GlobalAudit.restored.mpr ⟨f,?_,rfl⟩
  apply Runs.expose_normal
  have equation :
      evaluateFunctionBody r fn s (Branch.code (body r)) [count n] =
        Program.bind (functionDeclarationInstantiation r fn s (Branch.code (body r)) [count n])
          (fun _ => finish (body r)) := by
    simp only [evaluateFunctionBody,cert.shape.field,cert.shape.sync,cert.shape.symbol,cert.shape.width]
    rfl
  rw [equation]
  exact (Branch.setup cert.shape link.intrinsic room _).bind_normal branch

end Ecma262.Runtime.Tail.Resources.ScriptBranch
