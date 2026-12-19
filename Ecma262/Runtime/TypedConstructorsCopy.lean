module

public import Ecma262.Runtime.TypedConstructorsDispatch

@[expose] public section

namespace Ecma262.Runtime.TypedConstructors
open Buffer CollectionKeys
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

/-- Ordered steps retain any changes to the heap between consecutive
property reads, coercions and buffer accesses. -/
inductive Steps (step : α → Heap → Heap → Prop) : List α → Heap → Heap → Prop
  | nil : Steps step [] h h
  | cons (one : step i h m) (rest : Steps step is m f) : Steps step (i::is) h f

def drive (step : α → Program Unit) (items : List α) : Program Unit :=
  forIn items () fun i _ => Program.bind (step i) fun _ => .done (.yield ())

variable {δ : Dispatch} {r : Realm} {h m f : Heap} {a : PendingTypedArray} {src : ObjectId}

theorem drive_iff {step : α → Program Unit} {meaning : α → Heap → Heap → Prop}
    (one : ∀ {i h m}, Runs δ h (step i) m (.ok ()) ↔ meaning i h m) {items : List α} :
    Runs δ h (drive step items) f (.ok ()) ↔ Steps meaning items h f := by
  induction items generalizing h with
  | nil =>
    rw [drive,List.forIn_nil]
    exact ⟨fun run => by cases run; exact .nil,fun steps => by cases steps; exact .done⟩
  | cons i is ih =>
    have factor : drive step (i::is) = Program.bind (step i) (fun _ => drive step is) := by
      simp only [drive,List.forIn_cons,Bind.bind,Program.bind_assoc]
      rfl
    rw [factor]
    constructor
    · intro run
      obtain ⟨_,⟨⟩,hit,tail⟩ := normal run
      exact .cons (one.mp hit) (ih.mp tail)
    · intro steps
      cases steps with
      | cons head tail => exact Runs.bind_normal (one.mpr head) (ih.mpr tail)

def transfer (a : PendingTypedArray) (view : TypedArraySlots) (buffer : ObjectId)
    (i : Nat) : Program Unit := do
  let v ← getValueFromBuffer view.buffer (typedPosition view i) view.element true .unordered
  setValueInBuffer buffer (i * a.element.size) a.element v true .unordered

def Transfer (δ : Dispatch) (a : PendingTypedArray) (view : TypedArraySlots)
    (buffer : ObjectId) (i : Nat) (h f : Heap) :=
  ∃ m v, Runs δ h (getValueFromBuffer view.buffer
    (view.byteOffset + i * view.element.size) view.element true .unordered) m (.ok v) ∧
    Runs δ m (setValueInBuffer buffer (i * a.element.size) a.element v true .unordered) f (.ok ())

theorem transfer_iff {view : TypedArraySlots} {buffer : ObjectId} {i : Nat} :
    Runs δ h (transfer a view buffer i) f (.ok ()) ↔ Transfer δ a view buffer i h f := by
  unfold transfer Transfer
  rw [Nat.add_comm view.byteOffset]
  exact ⟨normal,fun ⟨_,_,read,write⟩ => Runs.bind_normal read write⟩

def copyData (r : Realm) (a : PendingTypedArray) (w : TypedWitness) : Program ObjectId := do
  let bytes := a.element.size * w.length
  if a.element == w.view.element then
    cloneArrayBuffer r w.view.buffer w.view.byteOffset bytes
  else
    let buffer ← allocateArrayBuffer r r.arrayBufferConstructor bytes
    unless w.view.element.big == a.element.big do return ← .raise .typeError
    drive (transfer a w.view buffer) (List.range w.length)
    return buffer

theorem typed_source (r : Realm) (a : PendingTypedArray) (src : ObjectId) :
    initializeTypedArrayFromTypedArray r a src = (do
      let w ← validateTypedArrayBounds src .sc
      let data ← copyData r a w
      attachTypedArray a.obj (fixedTypedArray data a.element 0 w.length)) := by
  simp only [initializeTypedArrayFromTypedArray,copyData,drive,
    Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,List.range_eq_range',
    Bind.bind,Program.bind_assoc,transfer]
  apply congrArg (Program.bind (validateTypedArrayBounds src .sc))
  funext w
  split
  · rfl
  simp only [Program.bind_assoc]
  apply congrArg (Program.bind (allocateArrayBuffer r r.arrayBufferConstructor _))
  funext b
  split
  · rw [Program.bind_assoc]; rfl
  · rfl

/-- Equal types preserve the backing bytes, including the NaN payload.
Different types require matching content types and an ordered read/write
for each index, with independent byte strides. -/
def Copied (δ : Dispatch) (r : Realm) (a : PendingTypedArray) (w : TypedWitness)
    (h f : Heap) (buffer : ObjectId) :=
  let bytes := a.element.size * w.length
  if a.element = w.view.element then
    Runs δ h (cloneArrayBuffer r w.view.buffer w.view.byteOffset bytes) f (.ok buffer)
  else
    ∃ m, Runs δ h (allocateArrayBuffer r r.arrayBufferConstructor bytes) m (.ok buffer) ∧
      w.view.element.big = a.element.big ∧
      Steps (Transfer δ a w.view buffer) (List.range w.length) m f

theorem copied_iff {w : TypedWitness} {b : ObjectId} :
    Runs δ h (copyData r a w) f (.ok b) ↔ Copied δ r a w h f b := by
  simp only [copyData,Copied,beq_iff_eq]
  split
  · rfl
  constructor
  · intro run
    obtain ⟨_,_,made,tail⟩ := normal run
    split at tail
    · rename_i same
      obtain ⟨_,⟨⟩,loop,done⟩ := normal tail
      cases done
      exact ⟨_,made,same,(drive_iff transfer_iff).mp loop⟩
    · cases tail
  · rintro ⟨_,made,same,steps⟩
    apply Runs.bind_normal made
    rw [ite_eq_left same]
    exact Runs.bind_normal ((drive_iff transfer_iff).mpr steps) .done

theorem typed_source_iff :
    Runs δ h (initializeTypedArrayFromTypedArray r a src) f (.ok ()) ↔
    ∃ m w last b cell, Runs δ h (validateTypedArrayBounds src .sc) m (.ok w) ∧
      Copied δ r a w m last b ∧ last.objects a.obj = some cell ∧
      f = last.set a.obj (cell.attachView (fixedTypedArray b a.element 0 w.length)) := by
  rw [typed_source]
  constructor
  · intro run
    obtain ⟨_,_,valid,tail⟩ := normal run
    obtain ⟨_,_,made,attached⟩ := normal tail
    obtain ⟨_,live,eq⟩ := attach_iff.mp attached
    exact ⟨_,_,_,_,_,valid,copied_iff.mp made,live,eq⟩
  · rintro ⟨_,_,_,_,_,valid,made,live,eq⟩
    exact Runs.bind_normal valid (Runs.bind_normal (copied_iff.mpr made)
      (attach_iff.mpr ⟨_,live,eq⟩))

/-- Even for a content-type mismatch, allocation occurs first and may
itself throw. If it succeeds, there are no element transfers. -/
theorem mismatch {w : TypedWitness} {b : ObjectId}
    (valid : Runs δ h (validateTypedArrayBounds src .sc) m (.ok w))
    (made : Runs δ m (allocateArrayBuffer r r.arrayBufferConstructor (a.element.size * w.length))
      f (.ok b)) (bad : w.view.element.big ≠ a.element.big) :
    Runs δ h (initializeTypedArrayFromTypedArray r a src) f (.error (.fault .typeError)) := by
  have different : a.element ≠ w.view.element := fun eq => bad (congrArg Element.big eq.symm)
  rw [typed_source]
  apply Runs.bind_normal valid
  apply Runs.bind_abrupt
  simp only [copyData,beq_iff_eq,different,bad,ite_false]
  exact Runs.bind_normal made .done

end Ecma262.Runtime.TypedConstructors
