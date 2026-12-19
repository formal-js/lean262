module

public import Ecma262.ParseNumeric

@[expose] public section

namespace Ecma262.Runtime

/-- Only these radices admit an implementation-approximated integer in
parseInt. Radix 10 has a separate option for more than 20 significant digits. -/
abbrev ApproximableRadix := {r : Radix // r.val ∉ [2,4,8,10,16,32]}

/-- Hooks receive the complete scanned digit spelling as code units. For
radices admitting approximation the third argument is the exact integer.
The defaults always select the exact mathematical value. -/
structure ParseIntPolicy where
  zeroAfterTwenty : List Nat → Bool := fun _ => false
  otherInteger : ApproximableRadix → List Nat → Nat → Int := fun _ _ n => n

instance : Inhabited ParseIntPolicy := ⟨{}⟩

end Ecma262.Runtime
