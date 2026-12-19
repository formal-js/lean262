module

public import Ecma262.NumberRendering.Shortest

@[expose] public section

namespace Ecma262.Number
open Rounding Rendering
set_option exponentiation.threshold 2200

/-- A successful spelling of a positive finite magnitude stays strictly
above the midpoint between zero and the first subnormal, and below the
out-of-range endpoint 2^1024. This applies even to nonminimal spellings. -/
theorem Numeral.represents.range {w : Numeral} (h : w.represents b m) (nz : m ≠ 0)
    (lower upper : Nat) (tiny : 2*scale ≤ b.val^lower) (huge : 2^1024 ≤ b.val^upper) :
    1 - (lower:Int) ≤ w.n ∧ w.n ≤ (upper:Int) := by
  obtain ⟨pos,lo,hi,value⟩ := h
  let e := w.n - w.k
  let a := e.toNat
  let d := (-e).toNat
  let n := w.s*b.val^a*scale
  have bp : 0 < b.val := by have := b.property; omega
  have hd := power_positive b d
  change roundTicks false n (b.val^d) hd = .finite false m at value
  constructor
  · apply Int.le_of_not_gt
    intro small
    have exp : w.k+a+lower ≤ d := by unfold a d e; omega
    have bound : 2*n ≤ b.val^d := by
      rw [show 2*n = w.s*b.val^a*(2*scale) by unfold n; ac_rfl]
      have grow := Nat.pow_le_pow_right bp exp
      rw [Nat.pow_add,Nat.pow_add] at grow
      exact Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_of_lt hi)) tiny) grow
    have zero := (roundTicks_zero_iff false n _ hd).mpr bound
    exact nz (Number.finite.inj (value.symm.trans zero)).2
  · apply Int.le_of_not_gt
    intro large
    have exp : upper+d ≤ w.k-1+a := by unfold a d e; omega
    have bound : grid limit * b.val^d ≤ n := by
      rw [grid_limit,Nat.mul_right_comm]
      apply Nat.mul_le_mul_right
      have grow := Nat.pow_le_pow_right bp exp
      rw [Nat.pow_add,Nat.pow_add] at grow
      exact Nat.le_trans (Nat.mul_le_mul_right _ huge)
        (Nat.le_trans grow (Nat.mul_le_mul_right _ lo))
    have edge := Nat.mul_le_mul_right (b.val^d) (grid_mono (Nat.sub_le limit 1))
    have inf := (roundTicks_inf_iff false n _ hd).mpr (by rw [Nat.add_mul]; omega)
    rw [value] at inf
    contradiction

theorem Numeral.represents.radix_range {w : Numeral} (h : w.represents b m) (nz : m ≠ 0) :
    -1074 ≤ w.n ∧ w.n ≤ 1024 :=
  h.range nz 1075 1024 (Nat.le_trans (by decide) (Nat.pow_le_pow_left b.property.1 1075))
    (Nat.pow_le_pow_left b.property.1 1024)

theorem Numeral.represents.decimal_range {w : Numeral} (h : w.represents decimal m) (nz : m ≠ 0) :
    -323 ≤ w.n ∧ w.n ≤ 309 :=
  h.range nz 324 309 (by decide) (by decide)

theorem Numeral.Shortest.format_length {w : Numeral} (h : w.Shortest b m) (nz : m ≠ 0) :
    (w.format b).length ≤ 1131 := by
  have k := h.digits_bound nz
  have limits := h.1.radix_range nz
  have exp : (digits decimal (w.n-1).natAbs).length ≤ 4 :=
    digits_length_le _ _ _ (by decide) (by change _ < 10000; omega)
  unfold Numeral.format
  dsimp only
  split
  · split
    · simp only [List.length_append,List.length_replicate,h.1.length]
      omega
    · split <;> simp [h.1.length] <;> omega
  · split <;> simp [h.1.length] <;> omega

theorem Numeral.Shortest.decimal_format_length {w : Numeral}
    (h : w.Shortest decimal m) (nz : m ≠ 0) :
    (w.format decimal).length ≤ 24 := by
  have k := h.decimal_bound nz
  have limits := h.1.decimal_range nz
  have exp : (digits decimal (w.n-1).natAbs).length ≤ 3 :=
    digits_length_le _ _ _ (by decide) (by change _ < 1000; omega)
  unfold Numeral.format
  dsimp only
  split
  next fixed =>
    have : decimal.val = 10 := rfl
    split
    · simp only [List.length_append,List.length_replicate,h.1.length]
      omega
    · split <;> simp [h.1.length] <;> omega
  · split <;> simp [h.1.length] <;> omega

end Ecma262.Number
