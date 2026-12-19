import Ecma262.Runtime.TypedArray

namespace Checks.TypedArray
open Ecma262 Ecma262.Runtime
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 2200

theorem auto_fits (obj buf : ObjectId) (e : Buffer.Element) (cap off : Nat) (h : off ≤ cap) :
    let w := TypedWitness.mk obj ⟨buf,e,off,none,none⟩ (some cap)
    w.outOfBounds = false ∧ w.byteLength + off ≤ cap ∧ cap < w.byteLength + off + e.size := by
  intro w
  have pos : 0 < e.size := by cases e with | float f => cases f <;> decide | _ => decide
  have limit := Nat.mod_lt (cap - off) pos
  have eq := Nat.mod_add_div (cap - off) e.size
  simp [w,TypedWitness.outOfBounds,TypedWitness.byteLength,TypedWitness.length,h,Nat.mul_comm _ e.size]
  omega

theorem in_bounds_location (w : TypedWitness) (bytes i : Nat)
    (live : w.cached = some bytes) (h : w.outOfBounds = false) (idx : i < w.length) :
    typedPosition w.view i + w.view.element.size ≤ bytes := by
  have mul := Nat.mul_le_mul_right w.view.element.size (Nat.succ_le_of_lt idx)
  rw [Nat.succ_mul] at mul
  unfold typedPosition
  cases count : w.view.arrayLength <;>
    simp [TypedWitness.outOfBounds,live,count] at h <;>
    simp [TypedWitness.length,count,live] at mul
  · have div := Nat.div_mul_le_self (bytes - w.view.byteOffset) w.view.element.size
    omega
  · omega

theorem fixed_end (obj buf : ObjectId) (e : Buffer.Element) (bytes : Nat) :
    (TypedWitness.mk obj (fixedTypedArray buf e bytes 0) (some bytes)).outOfBounds = false := by
  simp [TypedWitness.outOfBounds,fixedTypedArray]

theorem requested_fits (obj buf : ObjectId) (e : Buffer.Element) (fixed : Bool)
    (cap off n : Nat) (v : TypedArraySlots)
    (layout : typedArrayLayout buf e fixed cap off (some n) = .ok v) :
    (TypedWitness.mk obj v (some cap)).outOfBounds = false ∧
    (TypedWitness.mk obj v (some cap)).length = n := by
  simp only [typedArrayLayout] at layout
  split at layout
  · change Except.error Fault.rangeError = Except.ok _ at layout
    contradiction
  · change Except.ok (fixedTypedArray buf e off n) = Except.ok _ at layout
    cases layout
    simp [TypedWitness.outOfBounds,TypedWitness.length,fixedTypedArray]
    omega

theorem odd_capacity_fixed_rejected (buf : ObjectId) :
    typedArrayLayout buf .u16 true 7 2 none = .error .rangeError := rfl

theorem odd_capacity_tracking (buf : ObjectId) :
    typedArrayLayout buf .u16 false 7 2 none = .ok ⟨buf,.u16,2,none,none⟩ := rfl

theorem negative_zero : typedIndex .negZero = none := by decide +kernel
theorem positive_zero : typedIndex .zero = some 0 := by decide +kernel
theorem nan_invalid : typedIndex .nan = none := by decide +kernel

theorem invalid_still_coerces (δ : Dispatch) (r : Realm) (h : Heap) (c : Cell) (obj : ObjectId)
    (s : SymbolId) (found : h.objects obj = some c) (view : TypedArraySlots)
    (held : c.typedArray = some view) :
    Runs δ h (typedArraySetElement r obj .negZero (.symbol s)) h (.error (.fault .typeError)) := by
  refine .step (.read found) ?_
  have rejected (e : Buffer.Element) : typedArrayConvert r e (.symbol s) = .raise .typeError := by
    unfold typedArrayConvert
    split <;> rfl
  simp only [Program.bind,held,rejected]
  exact .done

theorem detached_undefined (δ : Dispatch) (h : Heap) (obj : ObjectId) (c b : Cell) (idx : Number)
    (view : TypedArraySlots) (found : h.objects obj = some c)
    (held : c.typedArray = some view) (backing : h.objects view.buffer = some b)
    (gone : b.buffer = some {data := none}) :
    Runs δ h (typedArrayGetElement obj idx) h (.ok .undefined) := by
  refine .step (.read found) ?_
  simp only [Program.bind,held]
  refine .step (.read backing) ?_
  simp only [Program.bind,gone]
  exact .step .resolve .done

theorem different_receiver_ignores_negative_zero (δ : Dispatch) (r : Realm) (h : Heap)
    (obj : ObjectId) (c b : Cell) (s : SymbolId) (view : TypedArraySlots)
    (found : h.objects obj = some c) (held : c.typedArray = some view)
    (backing : h.objects view.buffer = some b) (present : b.buffer = some {data := some (.localBytes [])}) :
    Runs δ h (typedSet r obj (.str (lit "-0")) (.symbol s) .null) h (.ok true) := by
  refine .step (.read found) ?_
  simp only [Program.bind,held]
  refine .step (.read backing) ?_
  simp only [Program.bind,present]
  exact .step .resolve .done

theorem read_one_byte (δ : Dispatch) (h : Heap) (obj buf : ObjectId) (c b : Cell)
    (found : h.objects obj = some c) (held : c.typedArray = some (fixedTypedArray buf .u8 0 1))
    (backing : h.objects buf = some b) (present : b.buffer = some {data := some (.localBytes [255]),byteLength := 1}) :
    Runs δ h (typedArrayGetElement obj .zero) h (.ok (.number (Number.ofInt 255))) := by
  refine .step (.read found) ?_
  simp only [Program.bind,held]
  refine .step (.read backing) ?_
  simp only [Program.bind,present]
  refine .step .resolve (.step (.read found) ?_)
  simp only [Program.bind,held]
  refine .step (.read backing) ?_
  simp only [Program.bind,present]
  refine .step .resolve (.step (.read backing) ?_)
  simp only [Program.bind,present]
  refine .step .resolve (.step (.read found) ?_)
  simp only [Program.bind,held]
  refine .step (.read backing) ?_
  simp only [Program.bind,present]
  refine .step .resolve (.step .resolve (.step .agent ?_))
  change Runs δ h ((decodeElement .u8 [255] δ.host.agent.littleEndian).bind
    (fun n => .done (typedValue n))) h _
  cases δ.host.agent.littleEndian <;> exact .done

theorem write_wrapped_byte (δ : Dispatch) (r : Realm) (h : Heap) (obj buf : ObjectId) (c b : Cell)
    (found : h.objects obj = some c) (held : c.typedArray = some (fixedTypedArray buf .u8 1 1))
    (backing : h.objects buf = some b)
    (present : b.buffer = some {data := some (.localBytes [4,0,8]),byteLength := 3}) :
    Runs δ h (typedArraySetElement r obj .zero (.number (Number.ofInt 511)))
      (h.set buf {b with buffer := some {data := some (.localBytes [4,255,8]),byteLength := 3}})
      (.ok ()) := by
  refine .step (.read found) ?_
  simp only [Program.bind,held]
  refine .step (.read found) ?_
  simp only [Program.bind,held]
  refine .step (.read backing) ?_
  simp only [Program.bind,present]
  refine .step .resolve (.step (.read found) ?_)
  simp only [Program.bind,held]
  refine .step (.read backing) ?_
  simp only [Program.bind,present]
  refine .step .resolve (.step (.read backing) ?_)
  simp only [Program.bind,present]
  refine .step .resolve (.step (.read backing) ?_)
  simp only [Program.bind,present]
  refine .step .resolve (.step .resolve (.step .agent ?_))
  refine .step (.read backing) (.step (.write backing) ?_)
  have wrap (nan : Buffer.Format.NaNChoice) (le : Bool) :
      Buffer.numericToRawBytes nan 0 .u8 (.number (Number.ofInt 511)) le rfl = [255] := by
    change Buffer.numericToRawBytes canonicalNaN 0 .u8 (.number (Number.ofInt 511)) le rfl = [255]
    cases le <;> decide +kernel
  simp only [fixedTypedArray,wrap]
  exact .done

theorem alignment_before_length (r : Realm) (obj buf : ObjectId) (s : SymbolId) :
    initializeTypedArrayFromArrayBuffer r ⟨obj,.u16⟩ buf (.number (Number.ofInt 1)) (.symbol s) =
      .raise .rangeError := rfl

theorem resizable_auto (δ : Dispatch) (r : Realm) (h : Heap) (obj buf : ObjectId) (c b : Cell)
    (found : h.objects obj = some c) (backing : h.objects buf = some b)
    (present : b.buffer = some {data := some (.localBytes [0,1,2]),byteLength := 3,maxByteLength := some 8}) :
    Runs δ h (initializeTypedArrayFromArrayBuffer r ⟨obj,.u16⟩ buf .undefined .undefined)
      (h.set obj (c.attachView ⟨buf,.u16,0,none,none⟩)) (.ok ()) := by
  refine .step (.read backing) ?_
  simp only [Program.bind,present]
  refine .step .resolve (.step (.read backing) ?_)
  simp only [Program.bind,present]
  refine .step .resolve (.step (.read backing) ?_)
  simp only [Program.bind,present]
  exact .step .resolve (.step (.read found) (.step (.write found) .done))

end Checks.TypedArray
