module

public import Ecma262.Rounding

@[expose] public section

namespace Ecma262.Number.Rounding

set_option exponentiation.threshold 2200

/-- Extend the binary64 rank grid by continuing its exponent blocks.
Only ranks from zero through `limit` are selection candidates. Measuring
coordinates in 2⁻¹⁰⁷⁴ units keeps all comparisons integral. -/
def grid (k : Nat) : Nat :=
  if k / 2^52 = 0 then k else (2^52 + k % 2^52) * 2^(k / 2^52 - 1)

def limit : Nat := 2047 * 2^52

theorem grid_finite (m : Magnitude) : grid m.val = ticks m := rfl

theorem grid_zero : grid 0 = 0 := by decide

theorem grid_limit : grid limit = 2^1024 * scale := by decide

/-- A carry to 2⁵³ is allowed. The grid coordinate then belongs to
the next exponent block with zero fraction bits. -/
theorem grid_block (s q : Nat) (lo : s = 0 ∨ 2^52 ≤ q) (hi : q ≤ 2^53) :
    grid (s * 2^52 + q) = q * 2^s := by
  unfold grid
  by_cases h : q < 2^52
  · have hs : s = 0 := by omega
    simp [hs, Nat.div_eq_of_lt h]
  by_cases htop : q = 2^53
  · have he : (s * 2^52 + q) / 2^52 = s+2 := by omega
    have hf : (s * 2^52 + q) % 2^52 = 0 := by omega
    rw [he,hf,ite_eq_right (by omega),show s+2-1 = s+1 by omega, Nat.pow_succ 2 s,
        Nat.mul_comm _ 2, ← Nat.mul_assoc, htop]
  have he : (s * 2^52 + q) / 2^52 = s+1 := by omega
  have hf : 2^52 + (s * 2^52 + q) % 2^52 = q := by omega
  rw [he,ite_eq_right (by omega),hf,Nat.add_sub_cancel]

theorem grid_step (k : Nat) : grid (k+1) = grid k + 2^(k / 2^52 - 1) := by
  let s := k / 2^52 - 1
  let q := k - s * 2^52
  have h : k = s*2^52 + q := by unfold q s; omega
  have lo : s = 0 ∨ 2^52 ≤ q := by unfold q s; omega
  have hi : q < 2^53 := by unfold q s; omega
  have a : grid k = q * 2^s := h ▸ grid_block s q lo (by omega)
  have b : grid (k+1) = (q+1) * 2^s := by
    rw [show k+1 = s*2^52+(q+1) by omega]
    exact grid_block _ _ (by omega) (by omega)
  rw [a,b,Nat.add_mul,Nat.one_mul]

theorem grid_strict {j k : Nat} (h : j < k) : grid j < grid k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [grid_step]
    have hp : 0 < 2^(k / 2^52 - 1) := Nat.pow_pos (by decide)
    by_cases e : j = k
    · rw [e]; omega
    have := ih (by omega)
    omega

theorem grid_mono {j k : Nat} (h : j ≤ k) : grid j ≤ grid k := by
  rcases Nat.eq_or_lt_of_le h with rfl | lt
  · exact Nat.le_refl _
  exact Nat.le_of_lt (grid_strict lt)

theorem significand_range (x : Nat) :
    let s := x.log2 - 52
    let q := x / 2^s
    (s = 0 ∨ 2^52 ≤ q) ∧ q < 2^53 := by
  by_cases hz : x = 0
  · subst x; decide
  intro s q
  have p : 0 < 2^s := Nat.pow_pos (by decide)
  have lower := Nat.log2_self_le hz
  have upper := (Nat.log2_lt hz).mp (Nat.lt_succ_self _)
  constructor
  · by_cases zero : s = 0
    · exact .inl zero
    right
    apply (Nat.le_div_iff_mul_le p).mpr
    rw [← Nat.pow_add,show 52+s = x.log2 by unfold s at *; omega]
    exact lower
  · apply (Nat.div_lt_iff_lt_mul p).mpr
    rw [← Nat.pow_add]
    exact Nat.lt_of_lt_of_le upper (Nat.pow_le_pow_right (by decide) (by unfold s; omega))

end Ecma262.Number.Rounding
