module

public import Ecma262.RoundingProof

@[expose] public section

namespace Ecma262.Number.Rendering
open Rounding

/-- The ratio of a nonzero endpoint to the preceding binary64 gap is at
most 2^53. This also holds where the two adjacent spacings differ. -/
theorem endpoint_bound (r : Nat) : grid (r+1) ≤ 2^53 * 2^(r / 2^52 - 1) := by
  let s := r / 2^52 - 1
  let q := r - s * 2^52
  have shape : r = s * 2^52 + q := by unfold q s; omega
  have lo : s = 0 ∨ 2^52 ≤ q := by unfold q s; omega
  have hi : q < 2^53 := by unfold q s; omega
  have eq : grid (r+1) = (q+1) * 2^s := by
    rw [show r+1 = s*2^52+(q+1) by omega]
    exact grid_block _ _ (by omega) hi
  rw [eq]
  exact Nat.mul_le_mul_right _ hi

theorem gap_bound {r d a : Nat} (h : 2^53 * a < grid (r+1) * d) :
    grid r * d + a < grid (r+1) * d := by
  have p := Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right d (endpoint_bound r))
  rw [Nat.mul_assoc] at p
  have := Nat.lt_of_mul_lt_mul_left p
  rw [grid_step,Nat.add_mul]
  omega

/-- Rounding a rational to the nearest integer makes at most half a unit
of error, including both directions of a midpoint tie. -/
theorem half_unit (q a : Nat) (ha : 0 < a) :
    2 * (roundEven q a * a) ≤ 2*q + a ∧ 2*q ≤ 2 * (roundEven q a * a) + a := by
  have eq := Nat.div_add_mod q a
  have rem := Nat.mod_lt q ha
  rw [Nat.mul_comm a] at eq
  unfold roundEven
  dsimp only
  split
  · rw [Nat.add_mul,Nat.one_mul]
    omega
  · omega

/-- If the unit used to quantize the input is strictly finer than
1/2^53 of its magnitude, rounding the resulting rational back to binary64
recovers the original rank. All coordinates are in 2⁻¹⁰⁷⁴ ticks. -/
theorem quantize (m : Magnitude) (a d : Nat) (ha : 0 < a) (hd : 0 < d)
    (fine : 2^53 * a < ticks m * d) :
    roundTicks false (roundEven (ticks m*d) a * a) d hd = .finite false m := by
  let n := roundEven (grid m.val * d) a * a
  have error : 2*n ≤ 2*(grid m.val*d) + a ∧ 2*(grid m.val*d) ≤ 2*n + a :=
    half_unit (grid m.val*d) a ha
  change 2^53 * a < grid m.val * d at fine
  have fits : m.val < limit := m.isLt
  have best : Best n d m.val := by
    refine ⟨Nat.le_of_lt fits,?_⟩
    intro k _ different
    left
    unfold distance
    by_cases below : k < m.val
    · have low : grid (m.val-1) * d + a < grid m.val * d := by
        have eq : m.val-1+1 = m.val := by omega
        have bound := gap_bound (r:=m.val-1) (a:=a) (d:=d) (by rwa [eq])
        rwa [eq] at bound
      have := Nat.mul_le_mul_right d (grid_mono (show k ≤ m.val-1 by omega))
      omega
    · have high := gap_bound (Nat.lt_trans fine (Nat.mul_lt_mul_of_pos_right
        (grid_strict (Nat.lt_succ_self m.val)) hd))
      have := Nat.mul_le_mul_right d (grid_mono (show m.val+1 ≤ k by omega))
      omega
  have eq := (rank_best n d hd).unique best
  have r : rank n d = m.val := by omega
  change (if h : rank n d < limit then finite false ⟨rank n d,h⟩ else inf false) = _
  rw [dite_eq_left (by omega)]
  exact congrArg (finite false) (Fin.ext r)

end Ecma262.Number.Rendering
