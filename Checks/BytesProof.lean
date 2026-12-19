import Ecma262.BytesProof

namespace Checks.BytesProof
open Ecma262 Ecma262.Buffer Ecma262.Memory
set_option exponentiation.threshold 2200
set_option maxRecDepth 8192

def nan : Format.NaNChoice
  | .binary16, _ => ⟨0x7e00,by decide⟩
  | .binary32, _ => ⟨0x7fc00000,by decide⟩
  | .binary64, _ => ⟨0x7ff8000000000000,by decide⟩

example (neg : Bool) (m : Magnitude) :
    Format.binary16.narrow (.finite neg m) = .inf neg ↔ 65520 * Number.scale ≤ Number.ticks m := by
  rw [Format.narrow_infinity_iff]
  rw [show Format.binary16.grid (Format.binary16.infinity-1) +
    Format.binary16.grid Format.binary16.infinity = 2*(65520*Number.scale) by decide]
  omega

example (neg : Bool) (m : Magnitude) :
    Format.binary32.narrow (.finite neg m) = .finite neg 0 ↔ Number.ticks m ≤ 2^924 := by
  rw [Format.narrow_zero_iff]
  change 2 * Number.ticks m ≤ 2^925 ↔ _
  omega

example (neg : Bool) (m : Magnitude) :
    Format.binary16.narrow (.finite neg m) = .finite neg 0 ↔ Number.ticks m ≤ 2^1049 := by
  rw [Format.narrow_zero_iff]
  change 2 * Number.ticks m ≤ 2^1050 ↔ _
  omega

example : Format.binary16.decode 0x8000 = .negZero := by decide
example : Format.binary16.decode 0x7c00 = .inf false := by decide
example : Format.binary16.decode 0xfc01 = .nan := by decide

/-- The counterexample from the note to Math.f16round. -/
theorem double_rounding :
    let k := Number.finite false 0x3ff0020000000001
    Format.binary16.narrow k = .finite false 0x3ff0040000000000 ∧
    Format.binary16.narrow (Format.binary32.narrow k) = Number.one := by
  decide +kernel

example : numericToRawBytes nan 0 (.float .binary16) (.number Number.negZero) false rfl =
    [0x80,0] := by decide

example : numericToRawBytes nan 0 (.float .binary32) (.number Number.one) true rfl =
    [0,0,0x80,0x3f] := by decide +kernel

example : numericToRawBytes nan 0 (.float .binary64) (.number (.finite false 1)) false rfl =
    [0,0,0,0,0,0,0,1] := by decide

example : numericToRawBytes nan 0 (.float .binary16)
    (rawBytesToNumeric (.float .binary16) [0x01,0xfc] true rfl) true rfl = [0,0x7e] := by
  decide

example (f : Format) (little : Bool) (bs : Bytes) (ok : bs.length = (Element.float f).size)
    (finiteOrInfinity : f.decode (unpack (endian little bs)) ≠ .nan) :
    numericToRawBytes nan 0 (.float f) (rawBytesToNumeric (.float f) bs little ok)
      little (float_input_compatible f bs little ok) = bs := by
  rw [float_read_write,ite_eq_right (mt (f.decode_nan (float_unpacked f little ok)).mpr
    finiteOrInfinity)]

end Checks.BytesProof
