module

public import Ecma262.Runtime.GeneratorAudit.Method
public import Ecma262.Runtime.ArrayPublic

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.GeneratorAudit
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {δ : Dispatch} {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {op : GeneratorMethod} {v recv : Value}
    {h f : Heap} {g : ObjectId} {c : Cell} {s : GeneratorSlots}
    {brand : Option JSString} {input out : Outcome Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

open ArrayPublic (observe)
open WeakConstructors (enter)
open GeneratorFunctions (Family Suspended methodName)
open StandardObjects (own Attributes)

private theorem active (fn : ObjectId) :
    Runs dispatch h (PromiseAudit.active r fn (generatorMethod r op recv v)) f out ↔
      observe r fn (applyTo dispatch r op recv v) h f out := by
  rw [PromiseAudit.active,GlobalAudit.restored,← method_iff]
  cases out with
  | ok v => simp only [BufferConstructors.exposed_ok,observe,enter,run,PromiseAudit.context,
      WeakConstructors.active]
  | error e =>
    simp only [CollectionAbrupt.expose_error,observe,enter,run,PromiseAudit.context,
      WeakConstructors.active]
    constructor
    · rintro ⟨_,⟨_,_,go,pub⟩,back⟩
      exact ⟨_,_,_,go,pub,back⟩
    · rintro ⟨_,_,_,go,pub,back⟩
      exact ⟨_,⟨_,_,go,pub⟩,back⟩

/-- Includes borrowed methods on arbitrary receivers. The built-in's
realm determines both TypeError identities and terminal result objects. -/
theorem installed (layout : Family r h false) (op : GeneratorMethod) (recv : Value)
    (args : List Value) :
    ∃ fn, own h (r.generatorProto false) (.str (methodName op)) =
        some (Attributes.data {} (.object fn)) ∧
      ∀ f out, Runs dispatch h (call (.object fn) recv args) f out ↔
        observe r fn (applyTo dispatch r op recv (argument args 0)) h f out := by
  obtain ⟨fn,found,bridge⟩ := layout.method_call (caller := initial) (opts := opts)
    (host := host) (policy := policy) op recv args
  exact ⟨fn,found,fun _ _ => (bridge _ _).trans (active fn)⟩

/-- Dot-call lookup on the ordinary prototype chain of the newly
created generator, before any script has replaced those properties. -/
theorem inherited {proto : ObjectId} {body : Statement} (created : Suspended h g false proto body)
    (blank : h.objects proto = some (GeneratorDefinitionAudit.prototype r false))
    (layout : Family r h false) (op : GeneratorMethod) (args : List Value) :
    ∃ fn, own h (r.generatorProto false) (.str (methodName op)) =
        some (Attributes.data {} (.object fn)) ∧
      ∀ f out, Runs dispatch h (invokeValue initial (.object g) (.str (methodName op)) args) f out ↔
        observe r fn (applyTo dispatch r op (.object g) (argument args 0)) h f out := by
  obtain ⟨fn,found,bridge⟩ := created.method (caller := initial) (opts := opts)
    (host := host) (policy := policy) blank layout op args
  exact ⟨fn,found,fun _ _ => (bridge _ _).trans (active fn)⟩

theorem accepted (live : h.objects g = some c) (found : c.generatorSlots = some s)
    (sync : s.asynchronous = false) (right : s.brand = brand) (free : s.state ≠ .executing) :
    applyTo δ r op (.object g) v brand h f out ↔ transition δ r op v g s.state h f out := by
  unfold applyTo
  rw [validate,OperatorsAudit.followed_assoc,object_at live,found]
  simp only [sync,right,bne_self_eq_false,Bool.false_or,beq_iff_eq,free,↓reduceIte,followed_success]

def Reject (recv : Value) (brand : Option JSString) (h : Heap) : Prop :=
  match recv with
  | .object g => ∃ c, h.objects g = some c ∧
      ∀ s, c.generatorSlots = some s → s.asynchronous = true ∨ s.brand ≠ brand ∨ s.state = .executing
  | _ => True

theorem rejected (bad : Reject recv brand h) :
    applyTo δ r op recv v brand h f out ↔ f = h ∧ out = .error (.fault .typeError) := by
  unfold applyTo
  cases recv <;> simp only [validate,followed_failure,ReferenceRecords.failure]
  rename_i g
  obtain ⟨c,live,invalid⟩ := bad
  rw [OperatorsAudit.followed_assoc,object_at live]
  cases slot : c.generatorSlots with
  | none => rw [followed_failure]; rfl
  | some s =>
    have bad := invalid s slot
    simp only [Bool.or_eq_true,bne_iff_ne,beq_iff_eq,or_assoc,bad,↓reduceIte,followed_failure,ReferenceRecords.failure]

/-- Even re-entrant calls get a fresh native error. They preserve the
running context stack, registration of continuations, and generator cell. -/
theorem rejected_public (layout : Family r h false) (bad : Reject recv none h)
    (op : GeneratorMethod) (args : List Value) :
    ∃ fn, own h (r.generatorProto false) (.str (methodName op)) =
        some (Attributes.data {} (.object fn)) ∧
      ∀ f out, Runs dispatch h (call (.object fn) recv args) f out ↔
      ∃ id, h.objects id = none ∧ f = h.set id (errorCell (r.errorProto (.native .typeError))) ∧
        out = .error (.thrown (.object id)) := by
  obtain ⟨fn,found,bridge⟩ := installed (initial := initial) (opts := opts)
    (host := host) (policy := policy) layout op recv args
  refine ⟨fn,found,?_⟩
  intro f out
  have bad' : Reject recv none (enter h r fn) := by cases recv <;> exact bad
  rw [bridge]
  cases out with
  | ok v => simp [observe,rejected bad']
  | error e =>
    simp only [observe,rejected bad',Except.error.injEq]
    constructor
    · rintro ⟨_,_,_,⟨rfl,rfl⟩,pub,rfl⟩
      obtain ⟨id,free,rfl,rfl⟩ := pub
      exact ⟨id,free,rfl,rfl⟩
    · rintro ⟨id,free,rfl,eq⟩
      cases eq
      exact ⟨_,_,_,⟨rfl,rfl⟩,⟨id,free,rfl,rfl⟩,rfl⟩

end Ecma262.Runtime.GeneratorAudit
