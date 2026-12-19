module

public import Ecma262.Runtime.Tail.Resources.MixedDrop

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Mixed
open InvariantAudit.Callable (context)
open Lexical (atStack)
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {h f : Heap} {opts : ScriptSyntax.Options} {initial r : Realm}
  {host : Host} {policy : Option Sort.Policy} {fn : ObjectId} {id : EnvId}
  {recv : Value} {s : FunctionSlots} {t : OrdinaryFunctionSyntax} {c : Cell}
  {out : Outcome Value}
local notation "machine" => ecmaDispatch initial opts host policy

/-- Specialization for an ordinary strict, parameterless function immediately
tail-calling its newly created arrow. Only the initial suspended stack is
saved. The invocation of the arrow has no continuation for the outer body.
The result of the arrow is the result of the entire call. -/
def direct (r : Realm) (fn : ObjectId) (s : FunctionSlots) (t : OrdinaryFunctionSyntax)
    (recv : Value) : Program Value := do
  let here ← prepareForOrdinaryCall r fn s none
  withContext here do
    ordinaryCallBindThis here s.thisMode recv
    functionDeclarationInstantiation r fn s ⟨[],body r t⟩ []
    dropBody t

private theorem direct_entry (shape : Strict s) (fresh : h.envs id = none)
    (p : ReturnsThis opts t) :
    Runs machine (entry h r fn s id) (do
      ordinaryCallBindThis (context r fn s id) s.thisMode recv
      functionDeclarationInstantiation r fn s ⟨[],body r t⟩ []
      dropBody t) f out ↔
      ∃ obj it last, Activation h r fn s id recv obj it p last ∧
        f = atStack last [] ∧ out = .ok recv := by
  simp only [Bind.bind,ProxyAudit.exact_bind (binds shape),fdi shape (body r t) rfl rfl rfl]
  rw [Conventions.steps_iff]
  constructor
  · rintro ⟨m,res,init,exec⟩
    obtain ⟨obj,it,free,iterator,gen,rfl,rfl⟩ := populate_iff.mp init
    obtain ⟨last,move,eq,ans⟩ :=
      ((prepared h r fn s id recv obj it).dropBody_iff p).mp exec
    exact ⟨obj,it,last,⟨fresh,free,iterator,gen,move⟩,eq,ans⟩
  · rintro ⟨obj,it,last,act,eq,ans⟩
    exact ⟨_,_,populate_run act.args act.iterator act.generator,
      ((prepared h r fn s id recv obj it).dropBody_iff p).mpr ⟨last,act.move,eq,ans⟩⟩

theorem direct_iff (shape : Strict s) (p : ReturnsThis opts t) :
    Runs machine h (direct r fn s t recv) f out ↔
      ∃ id obj it last, Activation h r fn s id recv obj it p last ∧
        f = atStack last h.contexts ∧ out = .ok recv := by
  have prep (i : EnvId) (fresh : h.envs i = none) :
      Runs machine h (prepareForOrdinaryCall r fn s none)
        (EnvironmentRecords.store h i (.function (raw fn s))) (.ok (context r fn s i)) := by
    simp only [prepareForOrdinaryCall,shape.mode]
    exact .step (.newEnv fresh) .done
  constructor
  · intro run
    cases run with
    | step alloc rest =>
      obtain ⟨i,fresh,rfl,rfl⟩ := EnvironmentRecords.evidence alloc
      simp only [Program.bind,shape.mode] at rest
      obtain ⟨final,exec,back⟩ := GlobalAudit.restored.mp rest
      have inv := direct_entry (fn := fn) (r := r) (recv := recv) (initial := initial)
        (host := host) (policy := policy) (f := final) (out := out) shape fresh p
      unfold entry raw at inv
      rw [shape.mode] at inv
      obtain ⟨obj,it,last,act,rfl,ans⟩ := inv.mp exec
      exact ⟨i,obj,it,last,act,back,ans⟩
  · rintro ⟨i,obj,it,last,act,rfl,rfl⟩
    unfold direct
    refine (prep i act.env).bind_normal (GlobalAudit.restored.mpr ⟨atStack last [],?_,rfl⟩)
    exact (direct_entry shape act.env p).mpr ⟨obj,it,last,act,rfl,rfl⟩

/-- Extensional equality at the full [[Call]] boundary, for all completions and
heaps. This includes choices of fresh identities, heap-visible enumeration
effects, all parameter objects, the captured environment and the restored
initial stack. The concrete one-frame bound is single_frame. -/
theorem specialize (live : h.objects fn = some c) (tag : c.flavor = .function s)
    (home : c.realm = some r) (shape : Strict s)
    (compiled : compileFunction r s opts = .ok ⟨[],body r t⟩) (p : ReturnsThis opts t) :
    Runs machine h (invoke fn (.call recv [])) f out ↔
      Runs machine h (direct r fn s t recv) f out :=
  (invocation live tag home shape compiled p).trans (direct_iff shape p).symm

theorem CallSite.last {ctx : ExecutionContext} {p : ReturnsThis opts t}
    (site : CallSite h ctx id recv) (move : Transfer p h ctx id f) :
    ∃ arrow child it,
      let d := destination h ctx id t arrow
      let a := p.closureAt h ctx id
      let u := a.ready (atStack d []) arrow child it
      Runs machine (atStack d []) (Lexical.target arrow) (atStack u []) (.ok recv) ∧
      u.contexts.length = 1 ∧ Agreement (a.ready d arrow child it).contexts u.contexts ∧
      u.envs id = h.envs id ∧ TemplateAudit.Exact machine u resolveThisBinding u recv ∧
      atStack f [] = atStack u [] := by
  obtain ⟨arrow,child,it,_,free,rfl⟩ := move
  obtain ⟨e,stored,value,_⟩ := site.outer
  have cap := capture (ctx := ctx) (arrow := arrow) p stored value
  obtain ⟨size,agree,retain,lookup⟩ := single_frame (δ := machine) p site free
  exact ⟨arrow,child,it,cap.dropped.called.mpr ⟨child,it,free,rfl,rfl⟩,size,agree,
    retain,lookup,(no_suspended _ _ _ _ _).symm⟩

end Ecma262.Runtime.Tail.Resources.Mixed
