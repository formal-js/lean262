module

public import Ecma262.Runtime.CallableAuditDispatch

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.CallableAudit
open Invariants InvariantAudit
open InvariantAudit.Inherited
open InvariantAudit.Callable (engine)
open TemplateAudit (Exact)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {δ : Dispatch} {h f mid : Heap} {i fn : ObjectId} {c : Cell}
  {k : Key} {g s : Accessor} {e b : Bool} {recv v : Value}
  {r home : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {P : ObjectId → Prop} {seen : Ledger}
local notation "D" => engine r opts host policy

variable {args : List Value}

def application (h f : Heap) (fn : ObjectId) (receiver : Value) (args : List Value)
    (reply : Outcome Value) : Invocation := ⟨h,f,.answer fn (.call receiver args) reply⟩

private theorem present {prop : Option Property} (path : Path δ h k i prop) :
    ∃ c, h.objects i = some c := by
  cases path with
  | hit first _ | stop first _ _ | next first _ _ _ => exact ⟨_,first.live⟩

theorem application_iff {out : Outcome Value} (live : callable h (some fn)) :
    realized r δ (application h f fn recv args out) ↔
      Runs δ h (exposeThrow (Callable.caller r h.contexts) (invoke fn (.call recv args))) f out :=
  ⟨fun exec => exec.1.2.2,fun exec => ⟨⟨rfl,live _ rfl,exec⟩,True.intro⟩⟩

theorem get_iff {out : Outcome Value}
    (path : Path δ h k i (some ⟨.accessor (some fn) s,e,b⟩))
    (live : callable h (some fn)) :
    realized r δ ⟨h,f,.answer i (.get k recv) out⟩ ↔
      realized r δ (application h f fn recv [] out) := by
  obtain ⟨_,found⟩ := present path
  rw [application_iff live,← getter_exposed path live]
  exact ⟨fun exec => exec.1.2.2,fun exec => ⟨⟨rfl,⟨_,found,rfl⟩,exec⟩,True.intro⟩⟩

theorem set_iff {out : Outcome Bool}
    (path : Path δ h k i (some ⟨.accessor g (some fn),e,b⟩))
    (live : callable h (some fn)) :
    realized r δ ⟨h,f,.answer i (.set k v recv) out⟩ ↔
      ∃ result, realized r δ (application h f fn recv [v] result) ∧ out = reply result := by
  obtain ⟨_,found⟩ := present path
  simp only [application_iff live,← setter_exposed path live]
  exact ⟨fun exec => exec.1.2.2,fun exec => ⟨⟨rfl,⟨_,found,rfl⟩,exec⟩,True.intro⟩⟩

/-- A body-level effect bound suffices for the history argument. The
operational equivalences above need no such bound. In particular the
actual call may mutate the holder or receiver, or throw after either. -/
structure Callback (r : Realm) (δ : Dispatch) (h : Heap) (fn : ObjectId)
    (recv : Value) (args : List Value) : Prop where
  active : callable h (some fn)
  run : ∀ f out, realized r δ (application h f fn recv args out) →
    Inherited.Change h f ∧ Callable.Published out

theorem Callback.permit (live : callable h (some fn))
    (scope : Callable.Permit P δ h fn (.call recv args)) :
    Callback r δ h fn recv args := by
  refine ⟨live,?_⟩
  intro f out exec
  obtain ⟨eff,ok⟩ := Callable.invoke_safe scope ((application_iff live).mp exec)
  exact ⟨.of_effects eff,ok⟩

theorem Callback.simple (found : h.objects fn = some c) (active : c.callable = true)
    (kind : c.flavor = .function slots) (origin : c.realm = some home)
    (compiled : compileFunction home slots opts = .ok code)
    (simple : Callable.Simple slots code) :
    Callback r D h fn recv args :=
  .permit (P := fun _ => False) ((callable_some h fn).mpr ⟨_,found,active⟩)
    ((Callable.permit_call found kind origin compiled recv args).mpr (simple.framed _ _))

/-- Adapt the earlier accessor-effect proof, which permits arbitrary
typed accessor definitions. These preserve callability of any function
target even if the property being defined points to that target. -/
theorem change (steps : Accessors.Effects h f) : Inherited.Change h f := by
  induction steps with
  | extend keep => exact .grow keep
  | edit live op =>
    cases op with
    | define k _ typed => exact .define live k typed
    | delete k => exact .delete live k
    | prevent => exact .update live (preserves_prevent _) id
    | prototype _ open_ => exact .update live (preserves_proto _ _ (.inl open_)) id
  | trans _ _ a b => exact a.trans b

theorem Callback.adapt (old : Accessors.Callback δ h (some fn) recv args) :
    Callback r δ h fn recv args := by
  refine ⟨old.1,?_⟩
  intro f out exec
  have ran := (application_iff old.1).mp exec
  cases out with
  | ok =>
    have raw := (call_invoke old.1).mpr (BufferConstructors.exposed_ok.mp ran)
    exact ⟨change (old.2 _ rfl _ _ raw).1,True.intro⟩
  | error =>
    obtain ⟨_,err,work,pub⟩ := CollectionAbrupt.expose_error.mp ran
    obtain ⟨eff,valid⟩ := old.2 _ rfl _ _ ((call_invoke old.1).mpr work)
    cases err with
    | returned => exact (valid _ rfl).elim
    | thrown => obtain ⟨rfl,rfl⟩ := pub;exact ⟨change eff,True.intro⟩
    | fault =>
      obtain ⟨_,free,rfl,rfl⟩ := pub
      exact ⟨change (eff.trans (.alloc free _)),True.intro⟩

end Ecma262.Runtime.CallableAudit
