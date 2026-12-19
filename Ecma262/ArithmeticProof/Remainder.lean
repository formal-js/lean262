module

public import Ecma262.ArithmeticProof.Product

@[expose] public section

namespace Ecma262.Number.Arithmetic
open Rounding
set_option exponentiation.threshold 2200

/-- A nonnegative tick count on a sufficiently coarse power-of-two grid
is exactly representable, including when the actual value is subnormal. -/
theorem representable {r k : Nat} (fits : r < grid limit)
    (precision : r < 2^53 * 2^k) (aligned : 2^k ∣ r) :
    ∃ m : Magnitude, ticks m = r := by
  by_cases zero : r = 0
  · exact ⟨0,zero.symm⟩
  let s := r.log2 - 52
  have le : s ≤ k := by
    rw [← Nat.pow_add] at precision
    have := (Nat.log2_lt zero).mpr precision
    unfold s
    omega
  have exact := Nat.div_mul_cancel (Nat.dvd_trans (Nat.pow_dvd_pow 2 le) aligned)
  obtain ⟨lo,hi⟩ := significand_range r
  let rank := s * 2^52 + r / 2^s
  have coord : grid rank = r := (grid_block s _ lo (Nat.le_of_lt hi)).trans exact
  have valid : rank < limit := Nat.lt_of_not_ge (fun h =>
    Nat.not_lt_of_ge (Nat.le_trans (grid_mono h) (Nat.le_of_eq coord)) fits)
  exact ⟨⟨rank,valid⟩,coord⟩

theorem tick_divisible (m : Magnitude) : 2^(m.val / 2^52 - 1) ∣ ticks m := by
  unfold ticks
  dsimp only
  split
  next subnormal => simp [subnormal]
  · exact Nat.dvd_mul_left _ _

/-- Truncating remainder of any two finite binary64 magnitudes has no
rounding error. When the dividend is at least the divisor, both share
the divisor's low zero bits and the residue is smaller than the divisor. -/
theorem remainder_representable (m n : Magnitude) (nonzero : n ≠ 0) :
    ∃ z : Magnitude, ticks z = ticks m % ticks n := by
  by_cases small : ticks m < ticks n
  · exact ⟨m,(Nat.mod_eq_of_lt small).symm⟩
  let k := n.val / 2^52 - 1
  have order : n.val ≤ m.val := Nat.le_of_not_gt (fun h => small (grid_strict h))
  have share : 2^k ∣ ticks m :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (by unfold k; omega)) (tick_divisible m)
  have aligned := (Nat.dvd_mod_iff (tick_divisible n)).mpr share
  have smaller := Nat.mod_lt (ticks m) (ticks_positive n nonzero)
  have upper : ticks n < 2^53 * 2^k := by
    unfold ticks
    dsimp only
    split
    next sub =>
      unfold k
      rw [sub]
      omega
    · exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))
  exact representable (Nat.lt_trans smaller (grid_strict n.isLt))
    (Nat.lt_trans smaller upper) aligned

/-- After canceling the common binary64 scale in the quotient,
truncation towards zero keeps the product of the operand signs. -/
theorem quotient_truncate (a b : Bool) (u v : Nat) :
    (signed a u).tdiv (signed b v) = signed (a ^^ b) (u/v) := by
  cases a <;> cases b <;> simp [signed,Int.neg_tdiv,Int.tdiv_neg]

/-- The mathematical expression x - y × truncate(x/y) in integer tick
units. The sign of y cancels, including for negative quotients. -/
def residue (x y : Int) := x - y * x.tdiv y

theorem residue_sign (a b : Bool) (u v : Nat) :
    residue (signed a u) (signed b v) = signed a (u%v) := by
  unfold residue
  rw [← Int.tmod_def]
  cases a <;> cases b <;> simp [signed,Int.neg_tmod,Int.tmod_neg,← Int.ofNat_tmod]

theorem finite_remainder_exact (a b : Bool) (m n : Magnitude) (hn : n ≠ 0) :
    ∃ z : Magnitude, remainder (.finite a m) (.finite b n) = .finite a z ∧
      signed a (ticks z) = residue (signed a (ticks m)) (signed b (ticks n)) ∧
      ticks z < ticks n := by
  obtain ⟨z,eq⟩ := remainder_representable m n hn
  refine ⟨z,?_,?_,by rw [eq]; exact Nat.mod_lt _ (ticks_positive n hn)⟩
  · rw [remainder,ite_eq_right hn,← eq]
    exact round_ticks_identity _ _
  · rw [eq,residue_sign]

theorem finite_exact (a : Bool) (z : Magnitude) (notNegativeZero : ¬(a ∧ z = 0)) :
    NumberFor (signed a (ticks z)) scale (.finite a z) := by
  have pos : 0 < scale := by decide
  have sign : decide (signed a (ticks z) < 0) = a := by
    cases a
    · simp [signed]
    · have h := ticks_positive z (fun hz => notNegativeZero ⟨rfl,hz⟩)
      simp [signed,h]
  apply (rational_iff _ _ pos _).mpr
  rw [sign,(signed_rank _ _).1]
  have scaled := roundTicks_scaled a (ticks z) 1 scale (by decide) pos
  simp only [Nat.one_mul] at scaled
  exact scaled.trans (round_ticks_identity a z)

theorem finite_remainder (a b : Bool) (m n : Magnitude) (hn : n ≠ 0) :
    let r := residue (signed a (ticks m)) (signed b (ticks n))
    if a ∧ r = 0 then remainder (.finite a m) (.finite b n) = negZero
    else NumberFor r scale (remainder (.finite a m) (.finite b n)) := by
  obtain ⟨z,out,eq,_⟩ := finite_remainder_exact a b m n hn
  rw [out,← eq]
  dsimp only
  split
  next neg =>
    obtain ⟨rfl,h⟩ := neg
    have zero : ticks z = ticks 0 := by simp [signed,ticks_zero] at *; assumption
    rw [ticks_injective zero]
    rfl
  next h =>
    apply finite_exact
    rintro ⟨rfl,rfl⟩
    exact h ⟨rfl,rfl⟩

end Ecma262.Number.Arithmetic
