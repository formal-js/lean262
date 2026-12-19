import Ecma262.ArithmeticProof.Finite

namespace Checks.RoundingProof
open Ecma262 Ecma262.Number Ecma262.Number.Rounding

set_option exponentiation.threshold 2200
set_option maxRecDepth 4096

theorem negative_underflow (n d : Nat) (hn : 0 < n) (h : 2*(n*scale) ≤ d) :
    NumberFor (-(n : Int)) d negZero := by
  have large : 0 < n*scale := Nat.mul_pos hn (Nat.pow_pos (by decide))
  have hd : 0 < d := by omega
  apply (rational_iff _ _ hd _).mpr
  simp only [Int.natAbs_neg,Int.natAbs_natCast,decide_eq_true (show -(n : Int) < 0 by omega)]
  exact (roundTicks_zero_iff true _ _ hd).mpr h

theorem least_subnormal_midpoint (neg : Bool) :
    roundTicks neg 1 2 (by decide) = finite neg 0 :=
  (roundTicks_zero_iff neg 1 2 (by decide)).mpr (by decide)

theorem second_subnormal_midpoint (neg : Bool) :
    roundTicks neg 3 2 (by decide) = finite neg 2 := by rfl

theorem smallest_normal_midpoint (neg : Bool) :
    roundTicks neg (2^53-1) 2 (by decide) = finite neg ⟨2^52,by decide⟩ := by rfl

theorem unit_carry (neg : Bool) :
    roundTicks neg ((2^54-1) * 2^1020) 1 (by decide) =
      finite neg ⟨1023 * 2^52,by decide⟩ := by rfl

theorem midpoint_overflows (neg : Bool) :
    roundTicks neg (grid (limit-1) + grid limit) 2 (by decide) = inf neg :=
  (roundTicks_inf_iff neg _ _ (by decide)).mpr (Nat.le_of_eq (Nat.mul_comm _ _))

theorem immediately_below_overflow (neg : Bool) :
    roundTicks neg (grid (limit-1) + grid limit - 1) 2 (by decide) =
      finite neg ⟨limit-1,by decide⟩ := by rfl

theorem above_range_overflows (neg : Bool) (n d : Nat) (hd : 0 < d)
    (huge : (2^1024 * scale) * d ≤ n) :
    roundTicks neg n d hd = inf neg := by
  apply (roundTicks_inf_iff neg n d hd).mpr
  have upper := Nat.mul_le_mul_right d (grid_mono (Nat.sub_le limit 1))
  rw [← grid_limit] at huge
  rw [Nat.add_mul]
  omega

/-- Reducing an arbitrary fraction before rounding preserves the result. -/
theorem equivalent_fractions (a b : Int) (d e : Nat) (he : 0 < e)
    (eq : a * e = b * d) (hx : NumberFor a d x) : NumberFor b e x := by
  apply (rational_iff _ _ he _).mpr
  rw [← rational_independent a b d e hx.1 he eq]
  exact (rational_iff a d hx.1 x).mp hx

export Ecma262.Number.Arithmetic (finite_add finite_multiply finite_divide)

end Checks.RoundingProof
