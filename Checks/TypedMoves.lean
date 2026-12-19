import Ecma262.Runtime.TypedMoves
import Ecma262.Runtime.BufferConstructors.Slots

namespace Ecma262.Runtime.TypedMoves.Checks
open Memory Buffer ReferenceRecords TypedConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2200

variable {r : Realm} {h : Heap} {o b arg : ObjectId} {c : Cell} {δ : Dispatch}

/-- A conversion hook fixture. The supplied callable returns itself for
@@toPrimitive, then performs the actual DetachArrayBuffer operation and
returns numeric zero. The algorithms and typed-array operations are the
runtime definitions. Only host Get and Call are supplied by the fixture. -/
def hook (b : ObjectId) : Dispatch where
  body := fun _ obj _ method => match method with
    | .get .. => some (.done (.object obj))
    | .call .. => some (do detachArrayBuffer b; return .number .zero)
    | _ => none

def detachedHeap (h : Heap) (r : Realm) (b : ObjectId) :=
  h.set b {localBuffer r .u8 1 [42] with
    buffer := some (detachedSlots {data := some (.localBytes [42]),byteLength := 1})}

private theorem zero_hook (data : Local h r .u8 o b 1 [42])
    (found : h.objects arg = some c) (callable : c.callable = true) :
    ArrayMoves.clamped (hook b) r (.object arg) 1 h (detachedHeap h r b) (.ok 0) := by
  have detach : Runs (hook b) h (detachArrayBuffer b) (detachedHeap h r b) (.ok ()) :=
    (BufferConstructors.detach_iff data.backing
      (b := {data := some (.localBytes [42]),byteLength := 1}) rfl rfl none).mpr ⟨rfl,rfl⟩
  rw [← ArrayMoves.run_clamped]
  refine .step (.invoke found (body := .done (.object arg)) rfl .done) (.step (.read found) ?_)
  simp only [Program.bind,callable]
  refine .step (.invoke found (body := do detachArrayBuffer b; return .number .zero)
    rfl (Runs.bind_normal detach .done)) .done

private theorem invalidated (data : Local h r .u8 o b 1 [42]) :
    TypedIndex.bounds (hook b) o (detachedHeap h r b) (detachedHeap h r b)
      (.error (.fault .typeError)) := by
  have view : (detachedHeap h r b).objects o = some (instanceCell (r.typedProto .u8)
      (fixedTypedArray b .u8 0 1)) := (Heap.get_other _ _ _ _ data.distinct).trans data.view
  apply detached (view := fixedTypedArray b .u8 0 1)
    (b := detachedSlots {data := some (.localBytes [42]),byteLength := 1}) view rfl
    (Heap.get_set ..) rfl rfl

/-- Identical effectful end conversions make both ranges empty. Only
fill observes the detachment. With a positive count copyWithin does too. -/
theorem detach_contrast (data : Local h r .u8 o b 1 [42])
    (found : h.objects arg = some c) (callable : c.callable = true) :
    let zero := ArrayFn.number 0
    let z := detachedHeap h r b
    Runs (hook b) h (typedMethod r .copyWithin (.object o) [zero,zero,.object arg]) z
      (.ok (.object o)) ∧
    Runs (hook b) h (typedMethod r .fill (.object o) [zero,zero,.object arg]) z
      (.error (.fault .typeError)) ∧
    Runs (hook b) h (typedMethod r .copyWithin (.object o) [.object arg,zero]) z
      (.error (.fault .typeError)) := by
  intro zero z
  have initial : TypedIndex.validate (hook b) (.object o) h h (.ok (fixed o b .u8 1)) :=
    fixed_bounds data
  have endAt : ArrayMoves.finishAt (hook b) r (.object arg) 1 h z (.ok 0) :=
    zero_hook data found callable
  have begin := absolute (δ := hook b) (i := 0) (n := 1) r h (by decide) (by decide)
  have last := absolute (δ := hook b) (i := 0) (n := 1) r z (by decide) (by decide)
  have bad := invalidated data
  refine ⟨copy_skip initial begin begin endAt (by change ArrayMoves.span 1 0 0 0 ≤ 0; decide),
    fill_invalid (r := r) initial (value := zero) (v := .number (.ofInt 0)) ?_ begin endAt bad,
    copy_invalid initial (zero_hook data found callable) last (last := 1)
      (stop := .undefined) ⟨rfl,rfl⟩ (by change 0 < ArrayMoves.span 1 0 0 1; decide) bad⟩
  exact .inl ⟨h,.ofInt 0,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

/-- The two binary32 little-endian elements have distinct quiet NaN
payloads. Regardless of the host's NaN and endian policies, overlapping
copyWithin duplicates their bytes exactly, rightmost byte first. -/
theorem overlap_nan (data : Local h r (.float .binary32) o b 3
    [17,0,192,127,42,0,192,127,0,0,0,0]) :
    ∃ z, Runs δ h (typedMethod r .copyWithin (.object o)
      [ArrayFn.number 1,ArrayFn.number 0,ArrayFn.number 2]) z (.ok (.object o)) ∧
      Local z r (.float .binary32) o b 3 [17,0,192,127,17,0,192,127,42,0,192,127] :=
  copy_fixed (δ := δ) data (by decide) (src := 0) (dst := 1) (last := 2)
    (by decide) (by decide) (by decide)

example : Buffer.Format.decode .binary32 0x7FC00011 = .nan ∧
    Buffer.Format.decode .binary32 0x7FC0002A = .nan := by decide +kernel

theorem bigint_reject (data : Local h r .u64 o b 0 []) (v : Number) :
    Runs δ h (typedMethod r .fill (.object o) [.number v,.object arg])
      h (.error (.fault .typeError)) := by
  refine fill_conversion_error (w := fixed o b .u64 0) (r := r)
    (recv := .object o) (value := .number v) (start := .object arg) (stop := .undefined)
    (fixed_bounds data) ?_
  rw [← TypedIndex.run_convert]
  exact Runs.done

def triple : Block .u8 3 := ⟨[3,7,1],rfl⟩

def byte (x : Uint8.Octet) : Sample .u8 := ⟨.number (.ofInt x.val),rfl⟩

theorem store_byte (a : AgentSettings) (x : Uint8.Octet) (ys : Block .u8 3) (i : Fin 3) :
    (ys.store a i (byte x)).data = replaceBytes ys.data i.val [x] := by
  have encoded : numericToRawBytes a.nan 0 .u8 (byte x).val a.littleEndian (byte x).property =
      [x] := by
    have eq := Uint8Audit.encodeByte a x a.littleEndian
    change Program.done (numericToRawBytes a.nan 0 .u8 (byte x).val a.littleEndian
      (byte x).property) = (Program.done ([x] : Bytes)) at eq
    have inj (u v : Bytes) (same : Program.done u = Program.done v) : u = v := by
      cases same; rfl
    exact inj _ _ eq
  simp only [Block.store,encoded,show Element.u8.size = 1 by rfl,Nat.mul_one]

theorem first (a : AgentSettings) : triple.load a 0 = byte 3 := by
  apply Subtype.ext
  obtain ⟨little,_⟩ := a
  cases little <;> rfl

theorem middle (a : AgentSettings) : triple.load a 1 = byte 7 := by
  apply Subtype.ext
  obtain ⟨little,_⟩ := a
  cases little <;> rfl

theorem last (a : AgentSettings) : triple.load a 2 = byte 1 := by
  apply Subtype.ext
  obtain ⟨little,_⟩ := a
  cases little <;> rfl

theorem three_reverse (a : AgentSettings) :
    (reversed a triple).data = [1,7,3] := by
  change ((triple.store a 0 (triple.load a 2)).store a 2 (triple.load a 0)).data = _
  rw [first,last,store_byte,store_byte]
  rfl

theorem three_fill (a : AgentSettings) :
    (filled a triple (byte 99) 1 3 (by decide)).data = [3,99,99] := by
  change ((triple.store a 1 (byte 99)).store a 2 (byte 99)).data = _
  rw [store_byte,store_byte]
  rfl

theorem three_clone (a : AgentSettings) :
    (cloned a triple (empty .u8 3)).data = [1,7,3] := by
  change ((((empty .u8 3).store a 0 (triple.load a 2)).store a 1 (triple.load a 1)).store a 2
    (triple.load a 0)).data = _
  rw [first,last,middle,store_byte,store_byte,store_byte]
  rfl

theorem odd_reverse (data : Local h r .u8 o b 3 triple.data) :
    ∃ z, Runs δ h (typedMethod r .reverse (.object o) []) z (.ok (.object o)) ∧
      Local z r .u8 o b 3 [1,7,3] := by
  simpa only [three_reverse] using! reverse_fixed (xs := triple) (δ := δ) data (by decide)

theorem nonzero_fill (data : Local h r .u8 o b 3 triple.data) :
    ∃ z, Runs δ h (typedMethod r .fill (.object o)
      [typedValue (byte 99).val,ArrayFn.number 1,ArrayFn.number 3]) z (.ok (.object o)) ∧
      Local z r .u8 o b 3 [3,99,99] := by
  simpa only [three_fill] using! fill_fixed (xs := triple) (δ := δ) data (by decide)
    (byte 99) 1 3 (by decide) (by decide)

theorem separate_result {target buf : ObjectId} {access : SharedAccess}
    (data : Local h r .u8 o b 3 triple.data)
    (typed : Record r h .u8) (buffer : BufferConstructors.Record r h false access)
    (free : h.objects target = none) (unused : h.objects buf = none) (ne : target ≠ buf) :
    ∃ z, Runs (ecmaDispatch r) h (typedMethod r .toReversed (.object o) []) z
        (.ok (.object target)) ∧
      Local z r .u8 o b 3 triple.data ∧ Local z r .u8 target buf 3 [1,7,3] := by
  simpa only [three_clone] using! toReversed_created (xs := triple) data typed buffer
    free unused ne (by decide)

end Ecma262.Runtime.TypedMoves.Checks
