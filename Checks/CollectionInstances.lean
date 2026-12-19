import Ecma262.Runtime.CollectionInstances

namespace Checks.CollectionInstances
open Ecma262 Ecma262.Runtime Ecma262.Collections Ecma262.Runtime.CollectionInstances

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {r owner caller : Realm} {h : Heap} {o p fn target : ObjectId}
    {k : Runtime.CollectionInstances.Kind} {δ : Dispatch} {c : Cell}

/-- The concrete realm layout supplies both constructor code identities
and ordinary prototype objects. Test the prototype installation operation
and allocate via the registered constructor in an unrelated caller. -/
theorem constructors (policy : RealmLayout.Policies) (base : Nat) (caller : Realm)
    (space : ∀ i : ObjectId, base < i.id → i.id < base + 129 → h.objects i = none)
    (k : Runtime.CollectionInstances.Kind) :
    let r := RealmLayout.realm policy base
    let built := RealmStages.build r h (RealmStages.initial r)
    let ctor := k.ctor r
    let proto := k.prototype r
    let start := built.set ctor (linked k r ((k.entry r).cell r))
    Runs (RealmStages.stageDispatch r) h (RealmStages.batch r (RealmStages.initial r)) built
      (.ok ()) ∧
    built.objects proto = some {base := Ordinary.create (some r.objectProto)} ∧
    Runs (RealmStages.stageDispatch r) built (installData ctor (key "prototype")
      (.object proto) false false) start (.ok ()) ∧
    ∀ o, start.objects o = none →
      Runs (ecmaDispatch caller) start (construct ctor) (start.set o (k.cell proto [])) (.ok o) := by
  intro r built ctor proto start
  obtain ⟨allocated,live,prototype⟩ := initial_allocation k (RealmStages.ready policy base h space)
  have header := link live (named k r) (by cases k <;> rfl) (by cases k <;> rfl)
  exact ⟨allocated,prototype,header.1,header.2.2.2 caller {} {} none⟩

/-- Different new targets select different prototypes, without changing
the built-in's choice of collection data slot. -/
theorem borrowed_prototype (caller : Realm)
    (live : h.objects fn = some c) (tag : Installed k r c)
    {targetCell : Cell} (found : h.objects target = some targetCell)
    (other : Installed k.other owner targetCell)
    (property : targetCell.base.own (key "prototype") =
      some ⟨.data (.object (k.other.prototype owner)) false,false,false⟩)
    (fresh : h.objects o = none) :
    Runs (ecmaDispatch caller) h (construct fn [] (some target))
      (h.set o (k.cell (k.other.prototype owner) [])) (.ok o) ∧
    Runs (ecmaDispatch caller) (h.set o (k.cell (k.other.prototype owner) []))
      (k.other.readSize owner o) (h.set o (k.cell (k.other.prototype owner) []))
      (.error (.fault .typeError)) := by
  refine ⟨?_,(size_and_brand (Heap.get_set ..) owner).2⟩
  exact overridden caller {} {} none (mid := enter h r fn) live tag
    (builtin_get found other.code property) fresh

theorem foreign_default (caller : Realm) (live : h.objects fn = some c)
    (tag : Installed k r c) {targetCell : Cell} (found : h.objects target = some targetCell)
    (realm : targetCell.realm = some owner)
    (lookup : Runs (ecmaDispatch caller) (enter h r fn) (get target (key "prototype"))
      (enter h r fn) (.ok .null))
    (fresh : h.objects o = none) :
    Runs (ecmaDispatch caller) h (construct fn [] (some target))
      (h.set o (k.cell (k.prototype owner) [])) (.ok o) :=
  fallback caller {} {} none (mid := enter h r fn) live tag lookup (by simp) found realm fresh

theorem size_shadow (live : h.objects o = some (Kind.map.cell p []))
    (r : Realm) (v : Value) :
    let name := Value.string (lit "size")
    let cell := Kind.map.cell p [some (name,v)]
    let after := h.set o cell
    Runs (ecmaDispatch r) h (ClosureIterators.mapMethod r .set (.object o) [name,v])
      after (.ok (.object o)) ∧
    Runs (ecmaDispatch r) after (ClosureIterators.mapMethod r .get (.object o) [name])
      after (.ok v) ∧
    Invariants.behavesAs (ecmaDispatch r) after (get o (key "size"))
      (invoke p (.get (key "size") (.object o))) := by
  intro name cell after
  have written := insert (δ := ecmaDispatch r) (r := r) live [name,v]
  have current : after.objects o = some cell := Heap.get_set ..
  exact ⟨written,.step (.read current) .done,
    (inherited (RegExpInstances.ecma r {} {} none) current (key "size") (.object o)).2.2.2⟩

theorem repeated_zero (live : h.objects o = some (Kind.set.cell p []))
    (r : Realm) :
    let positive := Value.number .zero
    let cell := Kind.set.cell p [some (positive,())]
    let after := h.set o cell
    Runs δ h (ClosureIterators.setMethod r .add (.object o) [.number .negZero])
      after (.ok (.object o)) ∧
    Runs δ after (ClosureIterators.setMethod r .add (.object o) [positive])
      (after.set o cell) (.ok (.object o)) ∧
    Runs δ (after.set o cell) (setEntries o) (after.set o cell) (.ok [some (positive,())]) := by
  intro positive cell after
  have current : after.objects o = some cell := Heap.get_set ..
  exact ⟨insert live [.number .negZero],insert current [positive],
    .step (.read (Heap.get_set ..)) .done⟩

theorem first_read_throws (ordinary : RegExpInstances.OrdinaryMethods δ)
    (proto : Runs δ h (getPrototypeFromConstructor r target k.prototype) h (.ok p))
    (fresh : h.objects o = none)
    (raised : Runs δ (h.set o (k.cell p [])) (invoke p (.get k.adder (.object o)))
      after (.error e)) :
    Runs δ h (k.create r (some target) (.object fn)) after (.error e) :=
  execution.mpr (.inl ⟨_,_,_,proto,fresh,getter_error ordinary (Heap.get_set ..)
    (by simp) raised⟩)

end Checks.CollectionInstances
