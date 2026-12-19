import Ecma262.Runtime.FormattingProof.Minimization
namespace Checks.NumberFormatting
open Ecma262 Ecma262.Runtime Ecma262.Runtime.NumberFormat
set_option exponentiation.threshold 4096
set_option maxHeartbeats 150000
set_option maxRecDepth 4096

theorem negative_zero_no_sign : sign true 0 = [] := by decide
theorem small_negative_keeps_sign : sign true 1 = [45] := by decide

theorem count_order_fixed (r : Realm) :
    toFixed r (.number .nan) (.number (.inf false)) = .raise .rangeError := rfl
theorem count_order_exponential (r : Realm) :
    toExponential r (.number .nan) (.number (.inf false)) =
      (do return .string (← formatDecimal .nan)) := rfl
theorem count_order_precision (r : Realm) :
    toPrecision r (.number .nan) (.number (.inf false)) =
      (do return .string (← formatDecimal .nan)) := rfl

theorem coercion_before_nonfinite (r : Realm) :
    toExponential r (.number .nan) (.bigint 0) = .raise .typeError ∧
    toFixed r (.number .nan) (.bigint 0) = .raise .typeError ∧
    toPrecision r (.number .nan) (.bigint 0) = .raise .typeError := ⟨rfl,rfl,rfl⟩

theorem receiver_first (r : Realm) (d : Value) :
    toExponential r .null d = .raise .typeError ∧
    toFixed r .null d = .raise .typeError ∧
    toPrecision r .null d = .raise .typeError := ⟨rfl,rfl,rfl⟩

theorem boxed_number (δ : Dispatch) (h : Heap) (obj : ObjectId) (c : Cell) (n : Number)
    (live : h.objects obj = some c) (slot : c.primitive = some (.number n)) :
    Runs δ h (thisNumberValue (.object obj)) h (.ok n) := by
  refine .step (.read live) ?_
  simp only [Program.bind,slot]
  exact .done

def half : Magnitude := ⟨1022 * 2^52, by decide⟩
def nineAndHalf : Magnitude := ⟨1026 * 2^52 + 3 * 2^48, by decide⟩
def binaryPointOne : Magnitude := ⟨0x3fb999999999999a,by decide⟩
def largest : Magnitude := ⟨2047 * 2^52 - 1,by decide⟩

theorem unique_decade (m : Magnitude) (positive : m ≠ 0) (d : Nat)
    (low : 10^d ≤ scaled m) (high : scaled m < 10^(d+1)) :
    decade (scaled m) 0 11 = d := by
  obtain ⟨lo,hi⟩ := scaled_bounds m positive
  obtain ⟨a,b⟩ := decade_bounds (scaled m) 0 11 lo (by simpa using hi)
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro wrong
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right (by decide) wrong) a) high
  · apply Nat.le_of_not_gt
    intro wrong
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right (by decide) wrong) low) b

theorem halfway_fixed : fixedInteger half 0 = 1 := by decide
theorem halfway_carry : significant nineAndHalf 0 = ⟨1,1⟩ := by
  simp only [significant]
  rw [unique_decade nineAndHalf (by decide) 1074 (by decide) (by decide)]
  decide
theorem subnormal : significant 1 5 = ⟨494066,-324⟩ := by
  simp only [significant]
  rw [unique_decade 1 (by decide) 750 (by decide) (by decide)]
  decide
theorem maximum : significant largest 16 = ⟨17976931348623157,308⟩ := by
  simp only [significant]
  rw [unique_decade largest (by decide) 1382 (by decide) (by decide)]
  decide
theorem point_one_exact : fixedInteger binaryPointOne 55 =
    1000000000000000055511151231257827021181583404541015625 := by decide

theorem precision_zero : precisionUnits 0 3 = [48,46,48,48] := by decide
theorem exponential_zero : exponentialUnits 0 0 = [48,101,43,48] := by
  change [48,101,43] ++ digits decimal 0 = _
  rw [digits]
  decide
theorem halfway_fixed_digits : fixedUnits half 2 = [48,46,53,48] := by
  have ds : digits decimal 50 = [53,48] := by
    rw [digits, dite_eq_right (show ¬ 50 < decimal.val by decide)]
    rw [digits]
    decide
  unfold fixedUnits
  rw [show fixedInteger half 2 = 50 by decide,ds]
  decide

end Checks.NumberFormatting
