import Ecma262.Runtime.WeakConstructors

namespace Checks.WeakConstructors
open Ecma262 Ecma262.Runtime Ecma262.Runtime.WeakConstructors

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {r : Realm} {h : Heap} {o fn : ObjectId} {s : SymbolId} {c : Cell}
  {slots : FinalizationSlots} {δ : Dispatch} {includeRef : Bool}

theorem registered_symbol (live : Record r h .ref includeRef) (fresh : h.objects o = none)
    (registered : Identity.registered h s = true) :
    Runs (ecmaDispatch r) h (construct (r.weakConstructor .ref) [.symbol s])
      (h.set o (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object o))) :=
  ref_invalid live (by simp [Identity.language, registered]) fresh

theorem unique_symbol (live : Record r h .ref includeRef) (fresh : h.objects o = none)
    (unique : Identity.registered h s = false) :
    let after := refHeap h o (r.weakProto .ref) (.symbol s)
    Runs (ecmaDispatch r) h (construct (r.weakConstructor .ref) [.symbol s]) after (.ok o) ∧
    ∃ method, Runs (ecmaDispatch r) after (get o (key "deref")) after (.ok (.object method)) ∧
      Runs (ecmaDispatch r) after (call (.object method) (.object o) [])
        (keep after (.symbol s)) (.ok (.symbol s)) := by
  obtain ⟨made,m,_,lookup,action⟩ := ref_and_deref (initial := r) (opts := {}) (host := {})
    (policy := none) (target := .symbol s) live (by simp [Identity.language,unique]) fresh
  exact ⟨made,m,lookup,action⟩

theorem cleared_registration (found : h.objects o = some c) (stored : c.finalization = some slots)
    (registered : Identity.registered h s = false) (held : Value)
    (pending : ⟨none,held,some (.symbol s)⟩ ∈ slots.cells) :
    Runs δ h (finalizationUnregister (.object o) (.symbol s))
      (removed h o c slots (.symbol s)) (.ok (.boolean true)) := by
  apply (unregister_iff found stored).mpr
  rw [ite_eq_left (show Identity.language h (.symbol s) = true from
    by simp [Identity.language,registered]),ite_eq_right (fun empty => empty _ pending rfl)]
  exact ⟨rfl,rfl⟩

private def replacement : Cell := {base := Ordinary.create none}
private def overwrite (o : ObjectId) : Host :=
  {makeJobCallback := fun _ => do write o replacement; return none}

/-- A raw host program can guess the fresh identity and mutate the registry
between allocation and callback installation. This example concerns only
Runs and makes no conformance claim for that host. -/
theorem raw_hook (live : Record r h .registry includeRef)
    (browser : r.browser = true) (found : h.objects fn = some c) (callable : c.callable = true)
    (fresh : h.objects o = none) :
    let dispatch := ecmaDispatch r {} (overwrite o)
    ¬ Preserves dispatch r fn ∧
      ∃ final cell, Runs dispatch h (construct (r.weakConstructor .registry) [.object fn])
        final (.ok o) ∧ final.objects o = some cell ∧ cell.realm = none ∧
        cell.base.prototype = none ∧ cell.finalization = some ⟨⟨fn,none⟩,[]⟩ := by
  intro dispatch
  let inside := enter h r (r.weakConstructor .registry)
  let p := r.weakProto .registry
  let before := inside.set o (registryBeforeCapture r p)
  let post := before.set o replacement
  let cell := registryAfterCapture replacement ⟨fn,none⟩
  have hook : HostLayer.Fields.Captured dispatch r.browser before post fn none := by
    rw [HostLayer.Fields.Captured,ite_eq_left browser]
    exact .step (.write (Heap.get_set ..)) .done
  constructor
  · intro frame
    have unchanged := frame inside post o p none hook
    have replaced : post.objects o = some replacement := Heap.get_set ..
    have eq := congrArg Cell.realm (Option.some.inj (replaced.symm.trans unchanged))
    change none = some r at eq
    contradiction
  refine ⟨{post.set o cell with contexts := h.contexts},cell,?_,Heap.get_set ..,rfl,rfl,rfl⟩
  apply live.constructed (nt := none) (args := [.object fn]) (final := post.set o cell)
  apply (registry_iff (show inside.objects fn = some c from found)).mpr
  rw [ite_eq_left callable]
  exact .inl ⟨inside,p,o,post,none,replacement,live.direct,fresh,hook,Heap.get_set ..,rfl,rfl⟩

end Checks.WeakConstructors
