module

public import Ecma262.Runtime.Tail.Resources.BranchExpression

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Branch
open InvariantAudit.Callable (context)
open CallableAudit (frame finish Concise)
open Effects (released Request Target)
open Lexical (atStack short)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {h f : Heap} {r initial : Realm} {opts : ScriptSyntax.Options}
  {host : Host} {policy : Option Sort.Policy} {fn g obj : ObjectId} {s : FunctionSlots}
  {id : EnvId} {δ : Dispatch} {n : Nat}
local notation "machine" => ecmaDispatch initial opts host policy

structure Compiled (opts : ScriptSyntax.Options) (r : Realm) (s : FunctionSlots) : Prop where
  shape : Concise s
  translated : compileFunction r s opts = .ok (code (body r))

def target (fn : ObjectId) (n : Nat) : Target := ⟨fn,.undefined,[count n]⟩

/-- Branching is driven by the parameter read, and the next argument is
computed by the ECMAScript evaluations. The loop carries only a call request. -/
def exit (r : Realm) : Program (Target ⊕ Value) := do
  let x ← evalValue r readX
  unless x.toBoolean r.options.web do return .inr (← evalValue r readX)
  let (value,ref) ← readOperand r (← readF)
  let recv ← callReceiver ref
  let actual ← args r
  unless ← isCallable value do return ← .raise .typeError
  prepareForTailCall
  return .inl (← Request.select ⟨value,recv,actual⟩)

theorem Entered.exit_stop (site : Entered h r fn s id 0) :
    Runs δ h (exit r) h (.ok (.inr (count 0))) :=
  (site.read (δ := δ)).bind_normal (site.read.bind_normal .done)

theorem Entered.exit_more (site : Entered h r fn s id (n+1)) :
    Runs δ h (exit r) (released h) (.ok (.inl (target fn n))) := by
  obtain ⟨read,operand,receiver⟩ := site.select (δ := δ)
  obtain ⟨c,live,_,_,yes⟩ := site.live
  have test : Runs δ h (isCallable (.object fn)) h (.ok true) := by
    rw [← yes]
    exact .step (.read live) .done
  have release : Runs δ h prepareForTailCall (released h) (.ok ()) :=
    Effects.release_iff.mpr ⟨rfl,rfl⟩
  have check : Runs δ (released h) (Request.select ⟨.object fn,.undefined,[count n]⟩)
      (released h) (.ok (target fn n)) := by
    have seen : (released h).objects fn = some c := live
    simp only [Request.select,Bind.bind,CollectionKeys.Methods.read_at seen,yes,ite_true]
    exact .done
  exact (site.read (δ := δ)).bind_normal (read.bind_normal (operand.bind_normal
    (receiver.bind_normal (site.argument.bind_normal (test.bind_normal
      (release.bind_normal (check.bind_normal .done)))))))

def enter (r : Realm) (s : FunctionSlots) (target : Target) : Program (Target ⊕ Value) := do
  let ctx ← prepareForOrdinaryCall r target.fn s none
  Effects.push .bounded ctx
  ordinaryCallBindThis ctx s.thisMode target.recv
  functionDeclarationInstantiation r target.fn s (code (body r)) target.args
  exit r

def stage (h : Heap) (r : Realm) (fn : ObjectId) (s : FunctionSlots)
    (id : EnvId) (g obj : ObjectId) (n : Nat) :=
  ready (short h) r fn s id g obj (count n)

theorem Compiled.compact (cert : Compiled opts r s) (link : Linked h r fn s)
    (room : Space h id g obj)
    (work : Runs machine (stage h r fn s id g obj n) (exit r) f ans) :
    Runs machine h (enter r s (target fn n)) f ans := by
  have skip (ctx : ExecutionContext) :
      ordinaryCallBindThis ctx s.thisMode .undefined = .done () := by
    rw [cert.shape.lexical];rfl
  let bare := EnvironmentRecords.store h id (.function (raw fn s))
  have prep : Runs machine h (prepareForOrdinaryCall r fn s none) bare (.ok (context r fn s id)) :=
    .step (.newEnv room.env) .done
  have push : Runs machine bare (Effects.push .bounded (context r fn s id))
      (frame (short h) r fn s id) (.ok ()) := (Effects.push_iff _ _).mpr ⟨rfl,rfl⟩
  have make := setup (initial := initial) (opts := opts) (host := host) (policy := policy)
    (fn := fn) (v := count n) cert.shape (link.stack (inheritedFrame h.contexts)).next
    (room.stack (inheritedFrame h.contexts)) (body r)
  simp only [enter,target,skip]
  exact prep.bind_normal (push.bind_normal (make.bind_normal work))

private theorem evaluation (shape : Concise s) :
    evaluateFunctionBody r fn s (code (body r)) [count n] =
      Program.bind (functionDeclarationInstantiation r fn s (code (body r)) [count n])
        (fun _ => finish (body r)) := by
  simp only [evaluateFunctionBody,shape.field,shape.sync,shape.symbol,shape.width]
  rfl

theorem Compiled.invoke (cert : Compiled opts r s) (link : Linked h r fn s)
    (room : Space h id g obj)
    (work : Runs machine (ready h r fn s id g obj (count n)) (finish (body r)) f (.ok value)) :
    Runs machine h (invokeAt fn n) (atStack f h.contexts) (.ok value) := by
  obtain ⟨c,live,tag,realm,_⟩ := link.live
  rw [invokeAt,StringInstances.invoke_iff live
    (InvariantAudit.Callable.call_dispatch tag realm cert.translated _ _ _)]
  refine .step (.newEnv room.env) ?_
  have skip (ctx : ExecutionContext) :
      ordinaryCallBindThis ctx s.thisMode .undefined = .done () := by
    rw [cert.shape.lexical];rfl
  simp only [Program.bind,cert.shape.ordinary,Bool.false_eq_true,↓reduceIte,skip]
  refine GlobalAudit.restored.mpr ⟨f,?_,rfl⟩
  apply Runs.expose_normal
  rw [evaluation cert.shape]
  exact (setup cert.shape link.next room _).bind_normal work

end Ecma262.Runtime.Tail.Resources.Branch
