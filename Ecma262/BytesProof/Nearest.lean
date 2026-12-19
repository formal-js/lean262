module

public import Ecma262.BytesProof.Grid

@[expose] public section

namespace Ecma262.Buffer.Format
open Number
set_option exponentiation.threshold 2200

def distance (f : Format) (n i : Nat) := n - f.grid i + (f.grid i - n)

/-- The finite formats' exact nearest-even criterion. The final
comparison endpoint is one step beyond the largest finite significand.
If chosen, this endpoint is encoded as infinity. -/
def Best (f : Format) (n r : Nat) : Prop :=
  r ≤ f.infinity ∧ ∀ i, i ≤ f.infinity → i ≠ r →
    f.distance n r < f.distance n i ∨
    (f.distance n r = f.distance n i ∧ f.coefficient r % 2 = 0 ∧ f.coefficient i % 2 = 1)

theorem Best.unique {f : Format} (hr : f.Best n r) (hi : f.Best n i) : r = i := by
  by_cases same : r = i
  · exact same
  have a := hr.2 i hi.1 (Ne.symm same)
  have b := hi.2 r hr.1 same
  omega

theorem best_grid (f : Format) {r : Nat} (ok : r ≤ f.infinity) : f.Best (f.grid r) r := by
  refine ⟨ok,?_⟩
  intro i _ different
  left
  unfold distance
  by_cases lt : i < r
  · have := f.grid_strict lt; omega
  · have := f.grid_strict (show r < i by omega); omega

theorem beyond (f : Format) (large : f.grid f.infinity ≤ n) : f.Best n f.infinity := by
  refine ⟨Nat.le_refl _,?_⟩
  intro i le diff
  have smaller := f.grid_strict (Nat.lt_of_le_of_ne le diff)
  left
  unfold distance
  omega

theorem best_adjacent (f : Format) {n r chosen : Nat} (hr : r < f.infinity)
    (lo : f.grid r ≤ n) (hi : n < f.grid (r+1))
    (select : (chosen = r ∧ Rounding.preferred (f.distance n r) (f.distance n (r+1)) r (r+1)) ∨
      (chosen = r+1 ∧ Rounding.preferred (f.distance n (r+1)) (f.distance n r) (r+1) r)) :
    f.Best n chosen := by
  unfold Rounding.preferred distance at select
  refine ⟨by omega,?_⟩
  intro i _ diff
  rw [parity,parity]
  unfold distance
  by_cases below : i < r
  · have := f.grid_strict below
    rcases select with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> omega
  by_cases above : r+1 < i
  · have := f.grid_strict above
    rcases select with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> omega
  rcases select with ⟨rfl,ok⟩ | ⟨rfl,ok⟩
  · rwa [show i = chosen+1 by omega]
  · rwa [show i = r by omega]

def rounded (f : Format) (n : Nat) :=
  let k := n.log2 - (f.fractionBits + f.shift)
  min (k * f.block + roundEven n (2^(f.shift+k))) f.infinity

theorem quotient_range (f : Format) (n : Nat) :
    let k := n.log2 - (f.fractionBits + f.shift)
    let q := n / 2^(f.shift+k)
    (k = 0 ∨ f.block ≤ q) ∧ q < 2*f.block := by
  by_cases zero : n = 0
  · subst n; cases f <;> decide
  intro k q
  have pos : 0 < 2^(f.shift+k) := Nat.pow_pos (by decide)
  have lower := Nat.log2_self_le zero
  have upper := (Nat.log2_lt zero).mp (Nat.lt_succ_self _)
  constructor
  · by_cases small : k = 0
    · exact .inl small
    right
    apply (Nat.le_div_iff_mul_le pos).mpr
    unfold block
    rw [← Nat.pow_add,show f.fractionBits + (f.shift+k) = n.log2 by unfold k at *; omega]
    exact lower
  · apply (Nat.div_lt_iff_lt_mul pos).mpr
    unfold block
    rw [Nat.mul_comm 2,← Nat.pow_succ,← Nat.pow_add]
    exact Nat.lt_of_lt_of_le upper (Nat.pow_le_pow_right (by decide) (by unfold k; omega))

/-- Global nearest-even proof on the complete target grid, including
subnormals, a carry into the next exponent, and overflow. -/
theorem rounded_best (f : Format) (n : Nat) : f.Best n (f.rounded n) := by
  let k := n.log2 - (f.fractionBits + f.shift)
  let u := 2^(f.shift+k)
  let q := n / u
  let r := k*f.block + q
  have pos : 0 < u := Nat.pow_pos (by decide)
  have rem := Nat.mod_lt n pos
  have range : (k = 0 ∨ f.block ≤ q) ∧ q < 2*f.block := f.quotient_range n
  have lower : f.grid r + n%u = n := by
    rw [f.grid_block k q range.1 (by omega)]
    exact Nat.div_add_mod' _ _
  have higher : f.grid (r+1) = f.grid r + u := by
    rw [show r+1 = k*f.block+(q+1) by unfold r; omega,
      f.grid_block k (q+1) (by omega) range.2,
      f.grid_block k q range.1 (by omega),Nat.add_mul,Nat.one_mul]
  have lo : f.grid r ≤ n := by omega
  have hi : n < f.grid (r+1) := by omega
  have even : r%2 = q%2 := by
    change (k*f.block + q)%2 = q%2
    generalize k = i
    generalize q = j
    cases f <;> simp only [block,fractionBits] <;> omega
  change f.Best n (min (k*f.block + roundEven n u) f.infinity)
  by_cases fits : r < f.infinity
  · change f.Best n (min (k*f.block +
      if 2*(n%u) > u ∨ 2*(n%u) = u ∧ q % 2 = 1 then q+1 else q) f.infinity)
    split
    · rw [← Nat.add_assoc,Nat.min_eq_left fits]
      apply f.best_adjacent fits lo hi
      right
      exact ⟨rfl,by unfold Rounding.preferred distance; omega⟩
    · rw [Nat.min_eq_left (Nat.le_of_lt fits)]
      apply f.best_adjacent fits lo hi
      left
      exact ⟨rfl,by unfold Rounding.preferred distance; omega⟩
  · have bound : r ≤ k*f.block + roundEven n u := by
      unfold r q roundEven
      dsimp only
      split <;> omega
    rw [Nat.min_eq_right (by omega)]
    exact f.beyond (Nat.le_trans (f.grid_mono (by omega)) lo)

theorem rounded_grid (f : Format) {r : Nat} (ok : r ≤ f.infinity) :
    f.rounded (f.grid r) = r :=
  (f.rounded_best _).unique (f.best_grid ok)

end Ecma262.Buffer.Format
