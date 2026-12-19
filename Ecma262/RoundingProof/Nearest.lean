module

public import Ecma262.RoundingProof.Grid

@[expose] public section

namespace Ecma262.Number.Rounding

/-- Scaled absolute error. When the input is n/d ticks, dividing this
by d and by 2¹⁰⁷⁴ gives the absolute error in mathematical units. -/
def distance (n d k : Nat) : Nat := n - grid k * d + (grid k * d - n)

def preferred (x y i j : Nat) : Prop :=
  x < y ∨ (x = y ∧ i % 2 = 0 ∧ j % 2 = 1)

def Best (n d r : Nat) : Prop :=
  r ≤ limit ∧ ∀ k, k ≤ limit → k ≠ r →
    preferred (distance n d r) (distance n d k) r k

theorem Best.unique {n d r s : Nat} (hr : Best n d r) (hs : Best n d s) : r = s := by
  by_cases same : r = s
  · exact same
  have a := hr.2 s hs.1 (Ne.symm same)
  have b := hs.2 r hr.1 same
  unfold preferred at *
  omega

theorem best_saturated {n d : Nat} (hd : 0 < d) (h : grid limit * d ≤ n) :
    Best n d limit := by
  refine ⟨Nat.le_refl _,?_⟩
  intro k hk diff
  have p := Nat.mul_lt_mul_of_pos_right (grid_strict (show k < limit by omega)) hd
  left
  unfold distance
  omega

theorem best_low {n d r : Nat} (hd : 0 < d) (h : r < limit)
    (lo : grid r * d ≤ n) (hi : n < grid (r+1) * d)
    (better : preferred (distance n d r) (distance n d (r+1)) r (r+1)) :
    Best n d r := by
  refine ⟨Nat.le_of_lt h,?_⟩
  intro k _ diff
  by_cases adjacent : k = r+1
  · exact adjacent.symm ▸ better
  left
  unfold preferred distance at *
  by_cases below : k < r
  · have := Nat.mul_lt_mul_of_pos_right (grid_strict below) hd
    omega
  have := Nat.mul_lt_mul_of_pos_right (grid_strict (show r+1 < k by omega)) hd
  omega

theorem best_high {n d r : Nat} (hd : 0 < d) (h : r < limit)
    (lo : grid r * d ≤ n) (hi : n < grid (r+1) * d)
    (better : preferred (distance n d (r+1)) (distance n d r) (r+1) r) :
    Best n d (r+1) := by
  refine ⟨h,?_⟩
  intro k _ diff
  by_cases adjacent : k = r
  · exact adjacent.symm ▸ better
  left
  unfold preferred distance at *
  by_cases below : k < r
  · have := Nat.mul_lt_mul_of_pos_right (grid_strict below) hd
    omega
  have := Nat.mul_lt_mul_of_pos_right (grid_strict (show r+1 < k by omega)) hd
  omega

def rank (n d : Nat) : Nat :=
  let shift := (n/d).log2 - 52
  shift * 2^52 + roundEven n (d * 2^shift)

/-- Quotient and remainder on this exponent's grid put the input between
two consecutive ranks. The first may already be outside binary64. -/
theorem bracket (n d s : Nat) (shift : s = (n/d).log2 - 52) :
    let u := d * 2^s
    let q := n / u
    let r := s * 2^52 + q
    grid r * d + n%u = n ∧ grid (r+1) * d = grid r * d + u := by
  intro u q r
  have range := significand_range (n/d)
  dsimp only at range
  rw [← shift,Nat.div_div_eq_div_mul] at range
  have lo : s = 0 ∨ 2^52 ≤ q := range.1
  have hi : q < 2^53 := range.2
  have a : grid r * d = u*q := by
    rw [grid_block _ _ lo (by omega), Nat.mul_comm _ q, Nat.mul_right_comm q]
    exact Nat.mul_assoc _ _ _
  have b : grid (r+1) * d = u*(q+1) := by
    rw [show r+1 = s*2^52+(q+1) by unfold r; omega,
        grid_block _ _ (by omega) (by omega), Nat.mul_comm _ (q+1), Nat.mul_right_comm (q+1)]
    exact Nat.mul_assoc _ _ _
  rw [a,b,Nat.mul_add,Nat.mul_one]
  exact ⟨Nat.div_add_mod _ _,rfl⟩

/-- Global nearest-even property of the rank chosen by roundTicks, with
the unbounded exponent extension clamped at the overflow endpoint. -/
theorem rank_best (n d : Nat) (hd : 0 < d) : Best n d (min (rank n d) limit) := by
  let s := (n/d).log2 - 52
  let u := d * 2^s
  let q := n / u
  let r := s * 2^52 + q
  have hu : 0 < u := Nat.mul_pos hd (Nat.pow_pos (by decide))
  have rem := Nat.mod_lt n hu
  have interval := bracket n d s rfl
  have low : grid r * d + n%u = n := interval.1
  have high : grid (r+1) * d = grid r * d + u := interval.2
  have lo : grid r * d ≤ n := by omega
  have hi : n < grid (r+1) * d := by omega
  have parity : r % 2 = q % 2 := by unfold r; omega
  change Best n d (min (s * 2^52 + roundEven n u) limit)
  by_cases hr : r < limit
  · have up : r+1 ≤ limit := hr
    unfold roundEven
    change Best n d (min (s * 2^52 + if 2*(n%u) > u ∨ 2*(n%u) = u ∧ q % 2 = 1 then q+1 else q) limit)
    split
    · rw [← Nat.add_assoc,Nat.min_eq_left up]
      apply best_high hd hr lo hi
      unfold preferred distance
      omega
    · rw [Nat.min_eq_left (Nat.le_of_lt hr)]
      apply best_low hd hr lo hi
      unfold preferred distance
      omega
  · have lower : r ≤ s * 2^52 + roundEven n u := by
      unfold roundEven r q
      simp only
      split <;> omega
    rw [Nat.min_eq_right (by omega)]
    exact best_saturated hd (Nat.le_trans (Nat.mul_le_mul_right d (grid_mono (by omega))) lo)

end Ecma262.Number.Rounding
