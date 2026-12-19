module

public import Ecma262.RoundingProof
public import Ecma262.MultiplySteps

@[expose] public section

namespace Ecma262.Number.Arithmetic
open Rounding
set_option exponentiation.threshold 2200

/-- Exact addition in integer tick units. The case where both operands
are −0 has a distinct zero-sign rule in Number::add. -/
theorem finite_add (a b : Bool) (m n : Magnitude) (notBoth : ¬ (a ∧ b ∧ m = 0 ∧ n = 0)) :
    NumberFor (signed a (ticks m) + signed b (ticks n)) scale (add (finite a m) (finite b n)) := by
  let z := signed a (ticks m) + signed b (ticks n)
  have hp : 0 < scale := Nat.pow_pos (by decide)
  have sign : (decide (z < 0) || (a && b)) = decide (z < 0) := by
    cases a <;> cases b <;> simp [z,signed] at *
    by_cases h : m = 0
    · have := ticks_positive n (notBoth h); omega
    have := ticks_positive m h
    omega
  apply (rational_iff _ _ hp _).mpr
  have scaled := roundTicks_scaled (decide (z < 0)) z.natAbs 1 scale (by decide) hp
  simp only [Nat.one_mul] at scaled
  change _ = roundTicks (decide (z < 0) || (a && b)) z.natAbs 1 (by decide)
  rw [sign]
  exact scaled

theorem finite_multiply (a b : Bool) (m n : Magnitude) (hm : m ≠ 0) (hn : n ≠ 0) :
    NumberFor (signed a (ticks m) * signed b (ticks n)) (scale * scale)
      (multiply (finite a m) (finite b n)) := by
  have hp : 0 < scale := Nat.pow_pos (by decide)
  have pos := Nat.mul_pos (ticks_positive m hm) (ticks_positive n hn)
  have sign : decide (signed a (ticks m) * signed b (ticks n) < 0) = (a ^^ b) := by
    cases a <;> cases b <;> simp [signed,Int.mul_neg,Int.neg_mul,← Int.natCast_mul] <;> omega
  apply (rational_iff _ _ (Nat.mul_pos hp hp) _).mpr
  rw [sign,Int.natAbs_mul]
  have abs : ∀ (s : Bool) (t : Nat), (signed s t).natAbs = t := fun s t => (signed_rank s t).1
  rw [abs,abs]
  exact roundTicks_scaled _ _ _ _ hp hp

theorem finite_divide (a b : Bool) (m n : Magnitude) (hm : m ≠ 0) (hn : n ≠ 0) :
    NumberFor (signed (a ^^ b) (ticks m)) (ticks n) (divide (finite a m) (finite b n)) := by
  have pos := ticks_positive m hm
  apply (rational_iff _ _ (ticks_positive n hn) _).mpr
  have sign : decide (signed (a ^^ b) (ticks m) < 0) = (a ^^ b) := by
    cases (a ^^ b) <;> simp [signed] <;> omega
  rw [sign,(signed_rank _ _).1]
  simp only [divide,dite_eq_right hn]

end Ecma262.Number.Arithmetic
