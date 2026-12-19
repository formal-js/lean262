module

public import Ecma262.ValueDomain.Pi.Circumference
public import Ecma262.ValueDomain.Pi.Enclosure
public import Ecma262.ValueDomain.LogConstants.Interior
public import Ecma262.MathBoundary

@[expose] public section

namespace Ecma262.ValueDomain.Real
open Circle
open scoped Algebra

/-- The two rational bounds hold for the real supremum. -/
theorem pi_bounds :
    ofInt 3141592653589793237 ≤ pi * ofInt (10^18:Nat) ∧
    pi * ofInt (10^18:Nat) ≤ ofInt 3141592653589793240 := by
  let K := 2 * 10^18
  have eq : pi * ofInt (10^18:Nat) = quarterLength * (K:Real) := by
    change 2*quarterLength*↑(10^18:Nat) = quarterLength * ↑(2 * 10^18:Nat)
    rw [cast_mul,cast_two]
    grind only
  rw [eq]
  obtain ⟨⟨s,p,low⟩,high⟩ := quadrant_bounds
  constructor
  · exact le_trans low (mul_le_mul_nonneg (quarter_upper p) (cast_nn K))
  have pos := cast_pos (show 0 < K by decide +kernel)
  have le : quarterLength ≤ divide (ofInt 3141592653589793240) K (ne_of_pos pos) := by
    apply quarter_least
    intro x h
    rw [← mul_le_iff pos,divide_mul]
    exact high x h
  have := mul_le_mul_nonneg le (.inl pos)
  rwa [divide_mul] at this

set_option exponentiation.threshold 2200

/-- ECMA-262, Math.PI. The whole geometric enclosure lies strictly
between the two adjacent binary64 rounding midpoints. -/
theorem pi_constant : Math.constant .pi = pi.toNumber := by
  symm
  exact LogConstants.between (a := 3141592653589793237) (b := 3141592653589793240)
    (d := 10^18) (e := 10^18) 0x400921fb54442d18 (by decide) (by decide) (by decide)
    pi_bounds.1 pi_bounds.2 (by decide +kernel) (by decide +kernel)

theorem pi_property : Math.constantProperty .pi =
    ⟨.data (.number pi.toNumber) false,false,false⟩ := by
  rw [← pi_constant]
  rfl

theorem pi_positive : 0 < pi := by
  have pos : 0 < ofInt (10^18:Nat) := (ofInt_lt 0 _).mpr (by decide)
  rw [← mul_lt_iff pos,zero_mul]
  exact lt_of_lt_of_le ((ofInt_lt 0 _).mpr (by decide)) pi_bounds.1

theorem Circle.quarterLength_pos : 0 < Circle.quarterLength := by
  have p := pi_positive
  change 0 < 2*quarterLength at p
  grind only

end Ecma262.ValueDomain.Real
