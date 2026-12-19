module

public import Ecma262.Runtime.Tail.Resources.MixedActivation
public import Ecma262.Runtime.Tail.Resources.MixedFinish

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Mixed
open InvariantAudit.Callable (context)
open Lexical (atStack)
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {h f : Heap} {opts : ScriptSyntax.Options} {initial r : Realm}
  {host : Host} {policy : Option Sort.Policy} {fn : ObjectId} {id : EnvId}
  {recv : Value} {s : FunctionSlots} {t : OrdinaryFunctionSyntax} {c : Cell}
  {out : Outcome Value}
local notation "machine" => ecmaDispatch initial opts host policy

private theorem stages (shape : Strict s) :
    evaluateFunctionBody r fn s ⟨[],body r t⟩ [] =
      Program.bind (populate r) (fun _ =>
        CallableAudit.finish (evaluateFunctionStatementList r (body r t))) := by
  rw [← fdi (r := r) (fn := fn) shape (body r t) rfl rfl rfl]
  simp only [evaluateFunctionBody,shape.field,shape.goal,shape.sync]
  rfl

theorem evaluate_iff (shape : Strict s) (fresh : h.envs id = none) (p : ReturnsThis opts t) :
    Runs machine (boundHeap h r fn s id recv)
      (evaluateFunctionBody r fn s ⟨[],body r t⟩ []) f out ↔
      ∃ obj it, Activation h r fn s id recv obj it p f ∧ out = .ok recv := by
  constructor
  · rw [stages shape,Conventions.steps_iff]
    rintro ⟨mid,res,setup,next⟩
    obtain ⟨obj,it,free,iterator,gen,rfl,rfl⟩ := populate_iff.mp setup
    have site := prepared h r fn s id recv obj it
    obtain ⟨last,answer,exec,done⟩ := Conventions.steps_iff.mp next
    obtain ⟨move,rfl⟩ := (site.finished_iff p).mp exec
    cases done
    exact ⟨obj,it,⟨fresh,free,iterator,gen,move⟩,rfl⟩
  · rintro ⟨_,_,act,rfl⟩
    exact evaluate shape act

private def enter (r : Realm) (fn : ObjectId) (s : FunctionSlots) (id : EnvId)
    (recv : Value) (t : OrdinaryFunctionSyntax) :=
  Program.bind (ordinaryCallBindThis (context r fn s id) s.thisMode recv)
    (fun _ => evaluateFunctionBody r fn s ⟨[],body r t⟩ [])

private theorem start_iff (shape : Strict s) (fresh : h.envs id = none) (p : ReturnsThis opts t) :
    Runs machine (entry h r fn s id) (enter r fn s id recv t) f out ↔
      ∃ obj it, Activation h r fn s id recv obj it p f ∧ out = .ok recv := by
  rw [enter,ProxyAudit.exact_bind (binds shape)]
  exact evaluate_iff shape fresh p

private theorem published (shape : Strict s) (fresh : h.envs id = none) (p : ReturnsThis opts t) :
    Runs machine (entry h r fn s id) (exposeThrow r (enter r fn s id recv t)) f out ↔
      ∃ obj it, Activation h r fn s id recv obj it p f ∧ out = .ok recv := by
  refine (Effects.expose_iff ?_).trans (start_iff shape fresh p)
  intro last answer run
  obtain ⟨_,_,_,rfl⟩ := (start_iff shape fresh p).mp run
  intro _ no
  cases no

/-- Full inversion for the mixed call, including invocation from another realm.
There is no prior assumption that the invocation terminates, that it is normal
or that the heap admits a fresh address. -/
theorem invocation (live : h.objects fn = some c) (tag : c.flavor = .function s)
    (home : c.realm = some r) (shape : Strict s)
    (compiled : compileFunction r s opts = .ok ⟨[],body r t⟩) (p : ReturnsThis opts t) :
    Runs machine h (invoke fn (.call recv [])) f out ↔
      ∃ id obj it last, Activation h r fn s id recv obj it p last ∧
        f = atStack last h.contexts ∧ out = .ok recv := by
  constructor
  · rw [StringInstances.invoke_iff live (InvariantAudit.Callable.call_dispatch tag home compiled _ _ _)]
    intro run
    cases run with
    | step alloc rest =>
      obtain ⟨i,fresh,rfl,rfl⟩ := EnvironmentRecords.evidence alloc
      simp only [Program.bind,shape.ordinary,Bool.false_eq_true,↓reduceIte,shape.mode] at rest
      obtain ⟨last,exec,back⟩ := GlobalAudit.restored.mp rest
      have inv := published (fn := fn) (r := r) (recv := recv) (initial := initial) (host := host)
        (policy := policy) (f := last) (out := out) shape fresh p
      unfold entry raw enter at inv
      rw [shape.mode] at inv
      obtain ⟨obj,it,act,rfl⟩ := inv.mp exec
      exact ⟨i,obj,it,last,act,back,rfl⟩
  · rintro ⟨_,_,_,last,act,rfl,rfl⟩
    exact invoked live tag home shape compiled act

end Ecma262.Runtime.Tail.Resources.Mixed
