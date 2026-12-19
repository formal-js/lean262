import Ecma262.Runtime.ParseGlobals
import Ecma262.Runtime.Descriptor

namespace Checks.ParseGlobals
open Ecma262 Ecma262.Runtime Ecma262.Runtime.ParseGlobals

set_option maxRecDepth 8192
set_option exponentiation.threshold 2200

theorem incomplete_exponent (up : NumericText.Choice) :
    longestDecimal up [45,48,101,43] 4 = some (2,Number.negZero) := by rfl

theorem infinity_suffix (up : NumericText.Choice) :
    parseFloatString up (lit "\t-Infinity%") = .inf true := by rfl

theorem hex_float_only_zero (up : NumericText.Choice) :
    parseFloatString up (lit "0x1234") = Number.zero := by rfl

theorem not_a_prefix (up : NumericText.Choice) :
    parseFloatString up (lit ".e+7") = .nan := by rfl

theorem fractional_exponent :
    parseFloatString (fun _ _ => false) (lit ".25e+2suffix") = Number.ofInt 25 := by
  decide +kernel

theorem decimal_marker :
    parseFloatString (fun _ _ => false) (lit "1..3") = Number.one := by
  decide +kernel

theorem invalid_radix (xs : List Nat) (radix : Int)
    (nz : radix ≠ 0) (bad : radix < 2 ∨ 36 < radix) : selectRadix radix xs = none := by
  have ne : radix ≠ 16 := by omega
  have inv : ¬(2 ≤ radix ∧ radix ≤ 36) := by omega
  simp [selectRadix,nz,ne,inv]

theorem no_digits (p : ParseIntPolicy) :
    parseIntString p (lit "0xZZ") 0 = .nan := by rfl

theorem negative_zero (p : ParseIntPolicy) :
    parseIntString p (lit "  -0X0!") 0 = Number.negZero := by rfl

theorem signed_hex (p : ParseIntPolicy) :
    parseInteger p [45,48,120,70,102,71] 0 = some (true,255) := by rfl

theorem explicit_decimal (p : ParseIntPolicy) :
    parseInteger p [48,120,70,102] 10 = some (false,0) := by rfl

theorem binary_stops (p : ParseIntPolicy) :
    parseInteger p [49,48,49,50] 2 = some (false,5) := by rfl

theorem letter_case :
    parseInteger {} [90,122] 36 = some (false,1295) := by rfl

def truncateLong : ParseIntPolicy := {zeroAfterTwenty := fun _ => true}

theorem zero_after_twenty :
    let input := [48,48] ++ List.replicate 21 49
    parseInteger truncateLong input 10 = some (false,111111111111111111110) ∧
    parseInteger {} input 10 = some (false,111111111111111111111) := by
  decide +kernel

theorem radix_conversion_even_for_empty (r : Realm) (symbolId : SymbolId) :
    parseInt r (.string JSString.empty) (.symbol symbolId) = .raise .typeError := by rfl

theorem string_before_radix (r : Realm) (symbolId : SymbolId) (radix : Value) :
    parseInt r (.symbol symbolId) radix = .raise .typeError := by rfl

theorem wrapped_radix :
    (Number.ofInt 4294967312).toInt32 = 16 := by decide +kernel

end Checks.ParseGlobals
