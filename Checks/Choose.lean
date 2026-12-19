import Ecma262.NumberRendering.Choose
import Ecma262.Runtime.Descriptor
open Ecma262.Runtime

namespace Checks.Choose
open Ecma262 Ecma262.Number

set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def text (n : Number) (b : Radix := decimal) : Units := (n.chooseString b).val.val

theorem exceptional (b : Radix) :
    text zero b = [48] ∧ text negZero b = [48] ∧
    text nan b = [78,97,78] ∧ text (.inf false) b = [73,110,102,105,110,105,116,121] ∧
    text (.inf true) b = [45,73,110,102,105,110,105,116,121] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem endpoints :
    text (.finite false 1) = literalUnits "5e-324" ∧
    text (.finite true 2) = literalUnits "-1e-323" ∧
    text (.finite false 0x7fefffffffffffff) = literalUnits "1.7976931348623157e+308" :=
  by decide +kernel

theorem normal_boundary :
    text (.finite false 0xfffffffffffff) = literalUnits "2.225073858507201e-308" ∧
    text (.finite false 0x10000000000000) = literalUnits "2.2250738585072014e-308" :=
  by decide +kernel

theorem decimal_layout :
    text (.finite false 0x3e7ad7f29abcaf48) = literalUnits "1e-7" ∧
    text (.finite false 0x3eb0c6f7a0b5ed8d) = literalUnits "0.000001" ∧
    text (.finite false 0x4415af1d78b58c40) = literalUnits "100000000000000000000" ∧
    text (.finite false 0x444b1ae4d6e2ef50) = literalUnits "1e+21" :=
  by decide +kernel

/-- The low neighbor is closer to this power of two but crosses its
lower rounding boundary. The upper neighbor still has only 16 digits. -/
theorem asymmetric :
    let w := (Numeral.chooseShortest decimal 0x60000000000000 (by decide)).val
    w.n = -306 ∧ w.k = 16 ∧ w.s = 7120236347223045 := by decide +kernel

theorem nearest_even_choices :
    text (.finite false 0x3e60000000000000) = literalUnits "2.9802322387695312e-8" ∧
    text (.finite false 0x4300000000000006) = literalUnits "562949953421312.8" :=
  by decide +kernel

theorem radices :
    text (.finite false 0x3fb999999999999a) ⟨2,by decide⟩ =
      literalUnits "0.0001100110011001100110011001100110011001100110011001101" ∧
    text (ofInt 1234) ⟨36,by decide⟩ = literalUnits "ya" ∧
    text (ofInt (-255)) ⟨16,by decide⟩ = literalUnits "-ff" :=
  by decide +kernel

end Checks.Choose
