module

public import Ecma262.Runtime.ViewConstructorsBytes
public import Ecma262.IndexProof.Numeral
public import Ecma262.Runtime.Uint8Audit.Installation
public import Ecma262.Runtime.WeakConstructors.Dispatch

@[expose] public section

namespace Ecma262.Runtime.Uint8Audit
open Buffer Memory Uint8
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {h : Heap} {o buf : ObjectId} {c backing : Cell}
  {view : TypedArraySlots} {b : BufferSlots} {xs : Bytes} {j : Nat}

theorem bits (x : Octet) : (Number.ofInt x.val).intForBits = (x.val : Int) := by
  obtain ⟨m,eq⟩ := Index.representable x.val (by omega)
  rw [Index.exact_integer eq,Number.intForBits,eq,Nat.mul_div_cancel _ (by decide : 0 < Number.scale)]
  rfl

theorem encodeByte (a : AgentSettings) (x : Octet) (little : Bool) :
    encodeElement a .u8 (.number (.ofInt x.val)) little = .done [x] := by
  change Program.done (endian little (pack (BitVec.ofInt 8 (Number.ofInt x.val).intForBits).toNat 1)) = _
  rw [bits,BitVec.toNat_ofInt]
  change Program.done (endian little (pack ((x.val : Int) % 256).toNat 1)) = _
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.toNat_natCast]
  cases little <;> simp [pack,endian,Nat.mod_eq_of_lt x.isLt]

theorem decodeByte (x : Octet) (little : Bool) :
    decodeElement .u8 [x] little = .done (.number (.ofInt x.val)) := by
  change Program.done (Numeric.number (.ofInt ((unpack (endian little [x])) : Int))) = _
  cases little <;> simp [endian,unpack]

theorem typedSlots (found : h.objects o = some c) (typed : c.typedArray = some view) :
    Runs δ h (typedArraySlots o) h (.ok view) := by
  refine .step (.read found) ?_
  simp only [Program.bind,typed]
  exact .done

theorem brand (found : h.objects o = some c) (typed : c.typedArray = some view)
    (u8 : view.element = .u8) : Runs δ h (validateUint8Array (.object o)) h (.ok o) := by
  unfold validateUint8Array
  apply Runs.bind_normal (show Runs δ h (requireObject (.object o)) h (.ok o) from .done)
  apply Runs.bind_normal (typedSlots found typed)
  simp only [u8]
  exact .done

theorem readByte (found : h.objects buf = some backing) (slot : backing.buffer = some b)
    (data : b.data = some (.localBytes xs)) {x : Octet} {rest : Bytes}
    (next : xs.drop j = x :: rest) :
    Runs δ h (getValueFromBuffer buf j .u8 true .unordered) h (.ok (.number (.ofInt x.val))) := by
  unfold getValueFromBuffer
  apply Runs.bind_normal (ViewConstructors.hasSlots found slot)
  rw [data]
  refine .step .resolve (.step .agent ?_)
  change Runs _ _ (decodeElement .u8 ((xs.drop j).take 1) _) _ _
  rw [next,show (x :: rest).take 1 = [x] by rfl,decodeByte]
  exact .done

def update (backing : Cell) (b : BufferSlots) (xs : Bytes) : Cell :=
  {backing with buffer := some {b with data := some (.localBytes xs)}}

theorem writeByte (found : h.objects buf = some backing) (slot : backing.buffer = some b)
    (data : b.data = some (.localBytes xs)) (ok : j + 1 ≤ xs.length) (x : Octet) :
    Runs δ h (setValueInBuffer buf j .u8 (.number (.ofInt x.val)) true .unordered)
      (h.set buf (update backing b (replaceBytes xs j [x]))) (.ok ()) := by
  unfold setValueInBuffer
  apply Runs.bind_normal (ViewConstructors.hasSlots found slot)
  rw [data]
  refine .step .resolve ?_
  simp only [Program.bind]
  change Runs _ _ (Program.bind (do if j + 1 > xs.length then return ← required none : Program Unit) _) _ _
  rw [ite_eq_right (Nat.not_lt.mpr ok)]
  refine .step .agent ?_
  simp only [Program.bind,Bind.bind,Option.getD_none,encodeByte]
  exact .step (.read found) (.step (.write found) .done)

end Ecma262.Runtime.Uint8Audit
