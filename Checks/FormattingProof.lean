import Ecma262.Runtime.FormattingProof
import Checks.NumberFormatting

namespace Checks.FormattingProof
open Ecma262 Ecma262.Runtime Ecma262.Runtime.NumberFormat Checks.NumberFormatting
set_option exponentiation.threshold 4096

example : FixedChoice half 0 1 := by
  rw [fixed_iff,halfway_fixed]
  rfl

example : ¬ FixedChoice half 0 0 := by
  rw [fixed_iff,halfway_fixed]
  decide

example (m : Magnitude) (f : Nat) (z : Int) (negative : z < 0) : ¬ FixedChoice m f z := by
  rw [fixed_iff]
  omega

example : FixedLayout half 2 [48,46,53,48] :=
  (fixed_layout_iff _ _ _).mpr halfway_fixed_digits.symm

example : SignificantChoice nineAndHalf 0 ⟨1,1⟩ :=
  (significant_iff _ (by decide) _ _).mpr halfway_carry.symm

example : ¬ SignificantChoice nineAndHalf 0 ⟨9,0⟩ := by
  rw [significant_iff _ (by decide),halfway_carry]
  decide

example : SignificantChoice 1 5 ⟨494066,-324⟩ :=
  (significant_iff _ (by decide) _ _).mpr subnormal.symm

example : SignificantChoice largest 16 ⟨17976931348623157,308⟩ :=
  (significant_iff _ (by decide) _ _).mpr maximum.symm

example : ExponentialLayout nineAndHalf 0 [49,101,43,49] := by
  have sig : Significand nineAndHalf 0 [49] 1 :=
    .inr ⟨by decide,1,(significant_iff _ (by decide) _ _).mpr halfway_carry.symm,
      Spells.digit (by decide)⟩
  exact ⟨_,_,sig,[49],rfl,[49],Spells.digit (by decide),rfl⟩

example : PrecisionLayout 0 3 [48,46,48,48] :=
  (precision_layout_iff _ _ (by decide) _).mpr precision_zero.symm

example : ExponentialLayout 0 0 [48,101,43,48] :=
  (exponential_layout_iff _ _ _).mpr exponential_zero.symm

example (m : Magnitude) (positive : m ≠ 0) :
    (digits decimal (significant m 100).coefficient).length = 101 :=
  (significant_choice m positive 100).1.length

example (δ : Dispatch) (h : Heap) (m : Magnitude) (positive : m ≠ 0) :
    ∃ us, Runs δ h (shortestExponential m) h (.ok us) ∧
      (sign true m ++ us).length ≤ 24 := by
  obtain ⟨us,run⟩ := shortest_total δ h m positive
  obtain ⟨w,ok,rfl⟩ := (shortest_layout_iff _ _).mp ((shortest_runs_iff _ _ _ _).mp run)
  exact ⟨_,run,shortest_bounded true m positive ok⟩

end Checks.FormattingProof
