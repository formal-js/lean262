import Ecma262.Runtime.TypedJoin

namespace Ecma262.Runtime.TypedJoin
open TypedConstructors
set_option maxRecDepth 8192
set_option exponentiation.threshold 2200

variable {r : Realm} {h z : Heap} {o buf : ObjectId} {v : TypedArraySlots} {b : BufferSlots}

/-- Both allocation paths have a concrete name before attachment.
Reading either getter preserves the heap and touches no backing store. -/
theorem pending_access {e : Buffer.Element} {proto : ObjectId} {withoutLength : Bool}
    (ins : Abstract r h) (found : h.objects o = some (pendingView proto e withoutLength)) :
    (Runs (ecmaDispatch r) h (access r (.sym r.tagSymbol) (.object o)) z out ↔
      z = h ∧ out = .ok (.string (typedArrayName e))) ∧
    (Runs (ecmaDispatch r) h (access r (key "buffer") (.object o)) z out ↔
      z = h ∧ out = .ok .undefined) :=
  ⟨pending_tag ins found rfl rfl,pending_buffer ins found rfl (.inl rfl)⟩

/-- Between MakeBasicObject and initializing [[TypedArrayName]], the
internal slots are present with undefined values. This is a private
allocation state, not a view exposed to ECMAScript code. -/
theorem before_name {proto : ObjectId} (ins : Abstract r h)
    (found : h.objects o = some (typedArrayCreate proto)) :
    (Runs (ecmaDispatch r) h (access r (key "buffer") (.object o)) z out ↔
      z = h ∧ out = .ok .undefined) ∧
    (Runs (ecmaDispatch r) h (access r (.sym r.tagSymbol) (.object o)) z out ↔
      z = h ∧ out = .ok .undefined) :=
  ⟨pending_buffer ins found rfl (.inr rfl),unbranded_tag ins found rfl rfl⟩

theorem after_attach {e : Buffer.Element} {proto : ObjectId} {withoutLength : Bool}
    (ins : Abstract r h)
    (found : h.objects o = some ((pendingView proto e withoutLength).attachView v)) :
    (Runs (ecmaDispatch r) h (access r (key "buffer") (.object o)) z out ↔
      z = h ∧ out = .ok (.object v.buffer)) ∧
    (Runs (ecmaDispatch r) h (access r (.sym r.tagSymbol) (.object o)) z out ↔
      z = h ∧ out = .ok (.string (typedArrayName v.element))) :=
  identity ins found rfl

example (ins : Abstract r h) (field : Metric) (n : Number) :
    (Runs (ecmaDispatch r) h (access r (.str field.label) (.number n)) z out ↔
      TypeError r h z out) ∧
    (Runs (ecmaDispatch r) h (access r (.sym r.tagSymbol) (.number n)) z out ↔
      z = h ∧ out = .ok .undefined) :=
  ⟨(unbranded ins (recv := .number n) trivial field).1,
   (unbranded ins (recv := .number n) trivial field).2.2⟩

example (ins : Abstract r h) (now : Current h o v b) (gone : b.detached = true) :
    Runs (ecmaDispatch r) h (access r (key "buffer") (.object o)) h (.ok (.object v.buffer)) ∧
    Runs (ecmaDispatch r) h (access r (key "byteOffset") (.object o)) h (.ok (.number .zero)) := by
  have bad : (sample o v b).outOfBounds = true := by simp [sample,gone,TypedWitness.outOfBounds]
  have outcome := fun value => now.invalidated (base := r) (opts := {}) (host := {}) (policy := none)
    (z := h) (out := .ok value) ins bad []
  exact ⟨((outcome _).2.1).mpr ⟨rfl,rfl⟩,((outcome _).1 .byteOffset).mpr ⟨rfl,rfl⟩⟩

example (ins : Abstract r h) (now : Current h o (fixedTypedArray buf .i32 4 0) b)
    (live : b.detached = false) (size : b.byteLength = 4) :
    Runs (ecmaDispatch r) h (access r (key "byteOffset") (.object o)) h
      (.ok (ArrayFn.number 4)) := by
  apply (now.access ins .byteOffset).mpr
  rw [sample,live,size]
  exact ⟨rfl,rfl⟩

example (ins : Abstract r h) (now : Current h o ⟨buf,.u16,2,none,none⟩ b)
    (live : b.detached = false) (size : b.byteLength = 7) :
    Runs (ecmaDispatch r) h (access r (key "length") (.object o)) h
      (.ok (ArrayFn.number 2)) ∧
    Runs (ecmaDispatch r) h (access r (key "byteLength") (.object o)) h
      (.ok (ArrayFn.number 4)) := by
  constructor
  · apply (now.access ins .length).mpr
    simp [sample,live,size,Metric.value,Metric.read,TypedWitness.length,
      TypedWitness.outOfBounds,Buffer.Element.size]
  · apply (now.access ins .byteLength).mpr
    simp [sample,live,size,Metric.value,Metric.read,TypedWitness.length,TypedWitness.byteLength,
      TypedWitness.outOfBounds,Buffer.Element.size]

example {a : SharedAccess} (ins : Abstract r h) (buffers : BufferConstructors.Record r h false a)
    (space : h.objects o = none) (free : h.objects buf = none) (distinct : o ≠ buf) :
    ∃ fn, Runs (ecmaDispatch r) (Resize.fresh r h o buf fn)
      (TypedPublic.publicCall r (lit "join") (.object o) [.object buf])
      (Resize.resized (Resize.fresh r h o buf fn) buf fn) (.ok (.string (lit "undefined"))) := by
  obtain ⟨fn,_,done,_⟩ := Resize.scenario ins buffers space free distinct
  exact ⟨_,done⟩

end Ecma262.Runtime.TypedJoin
