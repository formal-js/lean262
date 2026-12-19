import Ecma262.Runtime.ParseGlobalsAudit

namespace Checks.ParseGlobalsAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.ParseGlobalsAudit

set_option maxRecDepth 8192
set_option exponentiation.threshold 2200

/-- The accepted prefix ends before the incomplete exponent. Its
length counts code points in the trimmed string. -/
example (up : NumericText.Choice) :
    let s : JSString := ⟨[65279,8232,45,46,48,69,45,0xd800,0xdc00],by decide⟩
    let xs := UTF16.stringToCodePoints (trimmed s)
    Longest xs 3 ∧ ∀ p : DecimalParse (xs.take 3),
      Grammar.stringNumericValue up (Grammar.root p) = some .negZero := by
  exact (search_some up _ 3 _).mp rfl

example (up : NumericText.Choice) :
    FloatResult up ⟨[0xd800,49],by decide⟩ .nan := (parse_float_iff ..).mpr rfl

/-- This spelling is one above a midpoint between consecutive binary64
values at 2^67. The final significant digit changes the rounded Number. -/
private def middle := lit "147573952589676429313!"

example :
    FloatResult (fun _ _ => false) middle (.ofInt (2^67)) ∧
    FloatResult (fun _ _ => true) middle (.ofInt (2^67 + 2^15)) := by
  rw [parse_float_iff,parse_float_iff]
  decide +kernel

example :
    IntResult { zeroAfterTwenty := fun _ => true } middle 10 (.ofInt (2^67)) ∧
    IntResult {} middle 10 (.ofInt (2^67 + 2^15)) := by
  rw [parse_int_iff,parse_int_iff]
  decide +kernel

/-- With an explicit base of 36, x is a digit and the leading 0x
remains part of the numeral. At base 33 it stops the scan. -/
example :
    IntResult {} (lit "0xZ") 36 (.ofInt (33 * 36 + 35)) ∧
    IntResult {} (lit "0xZ") 33 .zero := by
  rw [parse_int_iff,parse_int_iff]
  decide +kernel

example (p : ParseIntPolicy) :
    IntResult p (lit "-0x") 16 .nan ∧ IntResult p (lit "-0x") 8 .negZero :=
  ⟨(parse_int_iff ..).mpr rfl,(parse_int_iff ..).mpr rfl⟩

/-- The hook receives the actual digit substring and the ideal integer.
It is bypassed completely for the protected binary radix. -/
private def alternate : ParseIntPolicy where
  otherInteger b ds n :=
    if b.val.val = 3 ∧ ds = [50,49] ∧ n = 7 then 8 else 99

example :
    IntResult alternate (lit " +213") 3 (.ofInt 8) ∧
    IntResult alternate (lit " +113") 2 (.ofInt 3) := by
  rw [parse_int_iff,parse_int_iff]
  decide +kernel

example (δ : Dispatch) (r : Realm) (fn : ObjectId) (recv : Value) (h : Heap) (i : SymbolId) :
    Runs δ h (builtinCall r fn (.globalFn .parseInt) recv [.string JSString.empty,.symbol i])
      h (.error (.fault .typeError)) := by
  rw [parseInt_error]
  exact .inr ⟨h,JSString.empty,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

example (δ : Dispatch) (r : Realm) (fn : ObjectId) (recv : Value) (h : Heap) :
    Runs δ h (builtinCall r fn (.globalFn .parseFloat) recv []) h (.ok (.number .nan)) := by
  rw [parseFloat_call]
  exact ⟨lit "undefined",.nan,⟨rfl,rfl⟩,(parse_float_iff ..).mpr rfl,rfl⟩

end Checks.ParseGlobalsAudit
