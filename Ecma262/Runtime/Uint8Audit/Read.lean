module

public import Ecma262.Runtime.Uint8Audit.Methods

@[expose] public section

namespace Ecma262.Runtime.Uint8Audit
open Memory Uint8
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {h mid final : Heap} {o : ObjectId} {backing : Cell}
  {view : TypedArraySlots} {b : BufferSlots} {xs bytes tail rev : Bytes} {i : Nat}

def reads (view : TypedArraySlots) (i n : Nat) (acc : Bytes) : Program Bytes := do
  let mut rev := acc
  for j in List.range' i n do
    let .number val ← getValueFromBuffer view.buffer (view.byteOffset + j) .u8 true .unordered |
      required none
    let u := val.intForBits.toNat
    let byte ← required (if h : u < 256 then some (⟨u,h⟩ : Octet) else none)
    rev := byte :: rev
  return rev.reverse

theorem get_bytes (o : ObjectId) :
    getUint8ArrayBytes o = Program.bind (validateTypedArrayBounds o .sc)
      (fun w => reads w.view 0 w.length []) := by
  simp only [getUint8ArrayBytes,reads,Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  rfl

theorem reads_cons {x : Octet} {n : Nat}
    (first : Runs δ h (getValueFromBuffer view.buffer (view.byteOffset+i) .u8 true .unordered)
      mid (.ok (.number (.ofInt x.val))))
    (rest : Runs δ mid (reads view (i+1) n (x :: rev)) final (.ok bytes)) :
    Runs δ h (reads view i (n+1) rev) final (.ok bytes) := by
  simp only [reads,List.range'_succ,List.forIn_cons,Bind.bind,Program.bind_assoc]
  apply Runs.bind_normal first
  simp only [bits,Int.toNat_natCast,dite_eq_left x.isLt]
  refine .step .resolve ?_
  exact rest

theorem local_reads (found : h.objects view.buffer = some backing) (slot : backing.buffer = some b)
    (data : b.data = some (.localBytes xs))
    (suffix : xs.drop (view.byteOffset + i) = bytes ++ tail) (rev : Bytes) :
    Runs δ h (reads view i bytes.length rev) h (.ok (rev.reverse ++ bytes)) := by
  induction bytes generalizing rev i with
  | nil => simp only [List.append_nil]; exact .done
  | cons x ys ih =>
    have later : xs.drop (view.byteOffset + (i+1)) = ys ++ tail := by
      rw [← Nat.add_assoc,← List.drop_drop,suffix]
      rfl
    apply reads_cons (readByte found slot data (x := x) (rest := ys ++ tail) suffix)
    simpa using ih later (x :: rev)

def slice (v : TypedArraySlots) (xs : Bytes) (n : Nat) := (xs.drop v.byteOffset).take n

theorem local_get (check : Runs δ h (validateTypedArrayBounds o .sc) mid (.ok w))
    (found : mid.objects w.view.buffer = some backing) (slot : backing.buffer = some b)
    (data : b.data = some (.localBytes xs)) (room : w.view.byteOffset + w.length ≤ xs.length) :
    Runs δ h (getUint8ArrayBytes o) mid (.ok (slice w.view xs w.length)) := by
  rw [get_bytes]
  apply Runs.bind_normal check
  let part := slice w.view xs w.length
  have len : part.length = w.length := by simp [part,slice]; omega
  have one := local_reads (δ := δ) (i := 0) (bytes := part)
    (tail := (xs.drop w.view.byteOffset).drop w.length) found slot data
    (List.take_append_drop _ _).symm []
  rw [len] at one
  exact one

end Ecma262.Runtime.Uint8Audit
