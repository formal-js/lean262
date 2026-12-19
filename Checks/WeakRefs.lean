import Ecma262.Runtime.WeakRefs
import Ecma262.Runtime.Laws

namespace Checks.WeakRefs
open Ecma262 Ecma262.Runtime

variable {δ : Dispatch} {h h' : Heap} {o target f ctor proto token : ObjectId}
  {c fn : Cell} {slots : FinalizationSlots} {r : Realm}

theorem require_new (kind : WeakKind) (args : List Value) :
    weakConstructor r kind none args = .raise .typeError := by cases kind <;> rfl

theorem reject_before_prototype :
    weakRefConstructor r (some ctor) .undefined = .raise .typeError ∧
    finalizationRegistryConstructor r (some ctor) .null = .raise .typeError :=
  ⟨rfl,rfl⟩

theorem initial_keep_alive (allocated : Runs δ h
    (ordinaryCreateFromConstructor r ctor (fun realm => realm.weakProto .ref) ["WeakRefTarget"]) h' (.ok o))
    (present : h'.objects o = some c) :
    Runs δ h (weakRefConstructor r (some ctor) (.object target))
      ({h' with keptAlive := h'.keptAlive ++ [Value.object target]}.set o
        {c.initializeSlots ["WeakRefTarget"] with weakRefTarget := some (some (.object target))}) (.ok o) := by
  apply Runs.bind_normal allocated
  exact .step .keepAlive (.step (.read present) (.step (.write present) .done))

theorem active_realm (standard : δ.host.makeJobCallback f = .done none)
    (present : h.objects f = some fn) (callable : fn.callable = true)
    (inherited : Runs δ h (getPrototypeFromConstructor r ctor (fun realm => realm.weakProto .registry))
      h' (.ok proto)) (fresh : h'.objects o = none) :
    Runs δ h (finalizationRegistryConstructor r (some ctor) (.object f))
      (h'.set o {
        base := Ordinary.create (some proto), realm := some r,
        finalization := some {callback := {callback := f}, cells := []}}) (.ok o) := by
  refine .step (.read present) ?_
  simp only [Program.bind,callable]
  apply Runs.bind_normal inherited
  refine .step (.alloc fresh) ?_
  apply Runs.bind_normal (JobCallback.unchanged_make r.browser f standard)
  refine .step (.read (Heap.get_set ..)) (.step (.write (Heap.get_set ..)) ?_)
  have stable (g : Enumeration.Guard) :
      g.write o (registryBeforeCapture r proto).base
        (registryAfterCapture (registryBeforeCapture r proto) {callback := f}).base = g := by
    change g.write o (Ordinary.create (some proto)) (Ordinary.create (some proto)) = g
    cases g <;> simp [Enumeration.Guard.write,Enumeration.changed,Ordinary.create]
  have collapse (j : ObjectId) (a b : Option Cell) :
      (if j = o then a else if j = o then b else h'.objects j) =
      (if j = o then a else h'.objects j) := by split <;> simp_all
  have noBuffer : (registryBeforeCapture r proto).buffer = none := rfl
  have preserved : (registryAfterCapture (registryBeforeCapture r proto) {callback := f}).buffer = none := rfl
  have never (i : ObjectId) : ¬(i = o ∧
      Option.any (fun b => !b.detached)
        ((if i = o then some (registryBeforeCapture r proto) else h'.objects i).bind Cell.buffer) = true) := by
    rintro ⟨rfl, impossible⟩
    simp [noBuffer] at impossible
  have kept : Heap.writeGuards o (some (registryBeforeCapture r proto))
      (registryAfterCapture (registryBeforeCapture r proto) {callback := f}).base h'.guards = h'.guards :=
    Heap.writeGuards_unchanged _ _ _ _ stable
  simp [Heap.set, fresh, kept, collapse, noBuffer, preserved, never, Heap.writeGuards_none]
  exact .done

theorem missing_slot (present : h.objects o = some c) (slot : c.weakRefTarget = none) :
    Runs δ h (weakRefPrototypeDeref (.object o)) h (.error (.fault .typeError)) := by
  refine .step (.read present) ?_
  simp only [Program.bind,slot]
  exact .done

theorem cleared_target (present : h.objects o = some c) (slot : c.weakRefTarget = some none) :
    Runs δ h (weakRefPrototypeDeref (.object o)) h (.ok .undefined) := by
  refine .step (.read present) ?_
  simp only [Program.bind,slot]
  exact .done

theorem keep_alive (visible : δ.maskedTarget v = false) (present : h.objects o = some c) (slot : c.weakRefTarget = some (some v)) :
    Runs δ h (weakRefPrototypeDeref (.object o)) {h with keptAlive := h.keptAlive ++ [v]}
      (.ok v) := by
  refine .step (.read present) ?_
  simp only [Program.bind,slot]
  have step : Runs δ h (weakRefDeref (some v)) (δ.derefHeap h v) (.ok (δ.derefResult v)) :=
    .step .derefTarget .done
  simp only [Dispatch.derefHeap,Dispatch.derefResult,visible,Bool.false_eq_true,ite_false] at step
  exact step

theorem reject_target_as_held (present : h.objects o = some c) (slot : c.finalization = some slots)
    (t : SymbolId) :
    Runs δ h (finalizationRegister (.object o) (.object target) (.object target) (.symbol t))
      h (.error (.fault .typeError)) := by
  refine .step (.read present) ?_
  simp only [Program.bind,slot,Value.sameValue,decide_true,↓reduceIte]
  exact .done

theorem target_as_token (present : h.objects o = some c) (slot : c.finalization = some slots) :
    Runs δ h (finalizationRegister (.object o) (.object target) .undefined (.object target))
      (h.set o {c with finalization := some {slots with
        cells := slots.cells ++ [⟨some (.object target),.undefined,some (.object target)⟩]}})
      (.ok .undefined) := by
  refine .step (.read present) ?_
  simp only [Program.bind,slot]
  exact .step (.write present) .done

theorem omitted_token (present : h.objects o = some c) (slot : c.finalization = some slots) :
    Runs δ h (weakMethod r .register (.object o) [.object target])
      (h.set o {c with finalization := some {slots with
        cells := slots.cells ++ [⟨some (.object target),.undefined,none⟩]}}) (.ok .undefined) := by
  refine .step (.read present) ?_
  simp only [Program.bind,slot]
  exact .step (.write present) .done

theorem survivors (xs : List FinalizationCell) (t : Value) (x : FinalizationCell) :
    x ∈ withoutToken xs t ↔ x ∈ xs ∧ x.token ≠ some t := by simp [withoutToken]

theorem no_removals (xs : List FinalizationCell) (t : Value) :
    (withoutToken xs t).length = xs.length ↔ ∀ x ∈ xs, x.token ≠ some t := by
  simp [withoutToken,List.length_filter_eq_length_iff]

theorem remove_all (present : h.objects o = some c) (slot : c.finalization = some slots)
    (matched : ∃ x ∈ slots.cells, x.token = some (.object token)) :
    Runs δ h (finalizationUnregister (.object o) (.object token))
      (h.set o {c with finalization := some {slots with
        cells := withoutToken slots.cells (.object token)}}) (.ok (.boolean true)) := by
  have ne : (withoutToken slots.cells (.object token)).length ≠ slots.cells.length := by
    rw [Ne,no_removals]
    obtain ⟨x,mem,e⟩ := matched
    exact fun absent => absent x mem e
  refine .step (.read present) ?_
  simp only [Program.bind,slot,ne,↓reduceIte]
  exact .step (.write present) .done

theorem no_matches (present : h.objects o = some c) (slot : c.finalization = some slots)
    (absent : ∀ x ∈ slots.cells, x.token ≠ some (.object token)) :
    Runs δ h (finalizationUnregister (.object o) (.object token)) h (.ok (.boolean false)) := by
  have eq := (no_removals _ _).mpr absent
  refine .step (.read present) ?_
  simp only [Program.bind,slot,eq,↓reduceIte]
  exact .done

end Checks.WeakRefs
