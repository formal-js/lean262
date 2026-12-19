module

public import Ecma262.NumberRendering.Spacing

@[expose] public section

namespace Ecma262.Number.Rendering
open Rounding
set_option exponentiation.threshold 2200

/-- Least element of any inhabited predicate on natural numbers. -/
theorem least (P : Nat → Prop) (k : Nat) (ok : P k) :
    ∃ j, P j ∧ ∀ i, P i → j ≤ i := by
  by_cases smaller : ∃ i, i < k ∧ P i
  · obtain ⟨i,lt,hi⟩ := smaller
    exact least P i hi
  · exact ⟨k,ok,fun i hi => Nat.le_of_not_lt (fun lt => smaller ⟨i,lt,hi⟩)⟩
termination_by k

theorem power_band (b : Radix) {start q : Nat} (pos : 0 < start) (large : start ≤ q) :
    ∃ j, start * b.val^j ≤ q ∧ q < start * b.val^(j+1) := by
  have gt : q < start * b.val^q := by
    have h := Nat.mul_le_mul_right (b.val^q) (show 1 ≤ start from pos)
    rw [Nat.one_mul] at h
    exact Nat.lt_of_lt_of_le (Nat.lt_pow_self b.property.1) h
  obtain ⟨j,bound,small⟩ := least (fun i => q < start * b.val^i) q gt
  cases j with
  | zero => simp at bound; omega
  | succ j => exact ⟨j,Nat.le_of_not_lt (fun h => Nat.not_succ_le_self j (small j h)),bound⟩

theorem quantized_band {q a lo hi : Nat} (ha : 0 < a) (low : lo*a ≤ q) (high : q < hi*a) :
    lo ≤ roundEven q a ∧ roundEven q a ≤ hi := by
  have half := half_unit q a ha
  constructor
  · apply Nat.le_of_not_lt
    intro bad
    have h := Nat.mul_le_mul_right a (show roundEven q a + 1 ≤ lo from bad)
    rw [Nat.add_mul,Nat.one_mul] at h
    omega
  · apply Nat.le_of_not_lt
    intro bad
    have h := Nat.mul_le_mul_right a (show hi + 1 ≤ roundEven q a from bad)
    rw [Nat.add_mul,Nat.one_mul] at h
    omega

theorem power_positive (b : Radix) (j : Nat) : 0 < b.val^j :=
  Nat.pow_pos (by have := b.property; omega)

theorem roundTicks_congr {n n' d d' : Nat} {hd : 0 < d} {hd' : 0 < d'}
    (h : n = n') (g : d = d') :
    roundTicks false n d hd = roundTicks false n' d' hd' := by
  subst n' d'
  rfl

/-- Cancel the common power of the radix to recover exactly the signed
exponent convention used in Numeral.represents. -/
theorem scaled_representation (b : Radix) (m : Magnitude) (s k j d : Nat)
    (positive : 1 ≤ k) (lo : b.val^(k-1) ≤ s) (hi : s < b.val^k)
    (value : roundTicks false (s*b.val^j*scale) (b.val^d) (power_positive b d) = .finite false m) :
    (Numeral.mk ((j:Int)-d+k) k s).represents b m := by
  refine ⟨positive,lo,hi,?_⟩
  let e := (j:Int)-d+(k:Int)-k
  change roundTicks false (s*b.val^e.toNat*scale) (b.val^(-e).toNat) _ = _
  rw [← roundTicks_scaled _ _ _ (b.val^(min j d)) _ (power_positive b _)]
  refine Eq.trans (roundTicks_congr ?_ ?_) value
  · rw [Nat.mul_right_comm _ scale,Nat.mul_assoc s,← Nat.pow_add,
      show e.toNat + min j d = j by unfold e; omega]
  · rw [← Nat.pow_add,show (-e).toNat + min j d = d by unfold e; omega]

/-- A radix with more than 2^53 possible low digit strings of length p
can express each positive binary64 magnitude with at most p+1 significant
digits. A carry at the top of a band produces a single leading 1. -/
theorem witness (b : Radix) (m : Magnitude) (nz : m ≠ 0) (p : Nat)
    (precision : 2^53 < b.val^p) :
    ∃ w : Numeral, w.represents b m ∧ w.k ≤ p+1 := by
  let d := 1074 + p
  let q := ticks m * b.val^d
  have positive : 1 ≤ ticks m := by
    have lt : 0 < m.val := by
      apply Nat.lt_of_not_ge
      intro h
      exact nz (Fin.ext (by simp; omega))
    have h := grid_strict lt
    rwa [grid_zero,grid_finite] at h
  have start : 0 < scale*b.val^p := Nat.mul_pos (by decide) (power_positive b p)
  have large : scale*b.val^p ≤ q := by
    have grow : scale ≤ b.val^1074 := Nat.pow_le_pow_left b.property.1 _
    have h := Nat.mul_le_mul_right (b.val^d) positive
    rw [Nat.one_mul] at h
    refine Nat.le_trans ?_ h
    unfold d
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ grow
  obtain ⟨j,low,high⟩ := power_band b start large
  let a := b.val^j * scale
  have ha : 0 < a := Nat.mul_pos (power_positive b j) (by decide)
  have lo : b.val^p * a ≤ q := by
    unfold a
    rw [← Nat.mul_assoc,Nat.mul_comm _ scale,← Nat.mul_assoc]
    exact low
  have hi : q < b.val^(p+1) * a := by
    rw [show b.val^(p+1) * a = scale*b.val^p*b.val^(j+1) by
      unfold a; rw [Nat.pow_succ,Nat.pow_succ]; ac_rfl]
    exact high
  let s := roundEven q a
  have recovers : roundTicks false (s*b.val^j*scale) (b.val^d) (power_positive b d) =
      .finite false m := by
    rw [Nat.mul_assoc]
    exact quantize m a _ ha _ (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right precision ha) lo)
  obtain ⟨ls,hs⟩ := quantized_band ha lo hi
  rcases Nat.eq_or_lt_of_le hs with eq | lt
  · have carry : s = b.val^(p+1) := eq
    rw [carry,← Nat.pow_add] at recovers
    have bound : 1 < b.val^1 := by rw [Nat.pow_one]; exact b.property.1
    exact ⟨_,scaled_representation b m 1 1 (p+1+j) d (by decide) (by simp) bound
      (by rwa [Nat.one_mul]),by simp⟩
  · exact ⟨_,scaled_representation b m s (p+1) j d (by omega) ls lt recovers,Nat.le_refl _⟩

end Ecma262.Number.Rendering
