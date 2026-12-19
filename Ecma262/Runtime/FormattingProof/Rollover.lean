module

public import Ecma262.Runtime.FormattingProof.Criteria

@[expose] public section

namespace Ecma262.Runtime.NumberFormat
set_option exponentiation.threshold 4096

/-- Inclusive comparison is essential here. At an exact midpoint the
larger integer wins even when the lower one is even. -/
theorem nearest_carry_iff {n d top : Nat} (hd : 0 < d) (below : n < top*d) :
    nearest n d = top ↔ 2*(top*d) ≤ 2*n + d := by
  have upper := (Nat.div_lt_iff_lt_mul hd).mpr below
  have div := Nat.div_add_mod n d
  rw [Nat.mul_comm d] at div
  have rem := Nat.mod_lt n hd
  by_cases last : n/d + 1 = top
  · subst top
    rw [Nat.add_mul,Nat.one_mul]
    unfold nearest
    split <;> omega
  · have far := Nat.mul_le_mul_right d (show n/d + 2 ≤ top by omega)
    rw [Nat.add_mul] at far
    unfold nearest
    split <;> omega

theorem nearest_halfway {n d : Nat} (half : 2*(n%d) = d) :
    nearest n d = n/d + 1 := by
  simp [nearest,half]

theorem fixed_halfway {m : Magnitude} {f : Nat}
    (half : 2*(Number.ticks m * 10^f % Number.scale) = Number.scale) :
    fixedInteger m f = Number.ticks m * 10^f / Number.scale + 1 := nearest_halfway half

/-- Exact carry boundary of a decimal band, expressed without rounding
operations. The carry from 99…9 creates 10…0 one decade higher. -/
theorem significant_carry (m : Magnitude) (positive : m ≠ 0) (f : Nat) :
    let n := scaled m * 10^f
    let d := decade (scaled m) 0 11
    let boundary := 2 * (10^(f+1)*10^d)
    significant m f =
      if boundary ≤ 2*n + 10^d then ⟨10^f,(d : Int)+1-1074⟩
      else ⟨nearest n (10^d),(d : Int)-1074⟩ := by
  intro n d boundary
  obtain ⟨lo,hi⟩ := scaled_bounds m positive
  have bounds := decade_bounds (scaled m) 0 11 lo (by simpa using hi)
  have denom : 0 < 10^d := Nat.pow_pos (by decide)
  have upper := (Nat.div_lt_iff_lt_mul denom).mp (quotient_bounds _ _ f bounds.1 bounds.2).2
  have carry := nearest_carry_iff denom upper
  unfold d at carry
  simp only [significant,carry]
  rfl

theorem significant_carry_iff (m : Magnitude) (positive : m ≠ 0) (f : Nat) :
    let n := scaled m * 10^f
    let d := decade (scaled m) 0 11
    (significant m f).exponent = (d:Int)+1-1074 ↔ 2*(10^(f+1)*10^d) ≤ 2*n + 10^d := by
  intro n d
  rw [significant_carry m positive]
  change _ ↔ 2*(10^(f+1)*10^d) ≤ 2*n + 10^d
  change (if 2*(10^(f+1)*10^d) ≤ 2*n + 10^d then Decimal.mk (10^f) ((d:Int)+1-1074)
    else ⟨nearest n (10^d),(d:Int)-1074⟩).exponent = _ ↔ _
  split
  · exact iff_of_true rfl (by assumption)
  next h =>
    exact iff_of_false (show (d:Int)-1074 ≠ (d:Int)+1-1074 by omega) h

theorem scaled_limits (m : Magnitude) (positive : m ≠ 0) :
    10^750 ≤ scaled m ∧ scaled m < 2*10^1382 := by
  have lower := Number.ticks_positive m positive
  have upper := Number.Rounding.grid_strict
    (show m.val < Number.Rounding.limit from m.isLt)
  rw [Number.Rounding.grid_finite,Number.Rounding.grid_limit] at upper
  unfold scaled
  constructor
  · have grow := Nat.mul_le_mul_right (5^1074) (show 1 ≤ Number.ticks m from lower)
    rw [Nat.one_mul] at grow
    exact Nat.le_trans (by decide) grow
  · exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right upper
      (Nat.pow_pos (by decide : 0 < 5) (n:=1074))) (by decide)

theorem decade_limits (m : Magnitude) (positive : m ≠ 0) :
    750 ≤ decade (scaled m) 0 11 ∧ decade (scaled m) 0 11 ≤ 1382 := by
  obtain ⟨lo,hi⟩ := scaled_bounds m positive
  obtain ⟨low,high⟩ := decade_bounds (scaled m) 0 11 lo (by simpa using hi)
  obtain ⟨min,max⟩ := scaled_limits m positive
  have a := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp (Nat.lt_of_le_of_lt min high)
  have b := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp
    (Nat.lt_of_le_of_lt low (Nat.lt_trans max (by decide : 2*10^1382 < 10^1383)))
  omega

theorem no_top_carry {n f k : Nat} (small : n < 2*10^k) :
    nearest (n*10^f) (10^k) ≠ 10^(f+1) := by
  have bound : n*10^f / 10^k < 2*10^f := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), Nat.mul_right_comm]
    exact Nat.mul_lt_mul_of_pos_right small (Nat.pow_pos (by decide))
  have pos : 0 < 10^f := Nat.pow_pos (by decide)
  rw [Nat.pow_succ]
  unfold nearest
  split <;> omega

theorem exponent_range (d f q : Nat) (limits : 750 ≤ d ∧ d ≤ 1382)
    (top : d = 1382 → q ≠ 10^(f+1)) :
    let a := if q = 10^(f+1) then Decimal.mk (10^f) ((d:Int)+1-1074)
      else ⟨q,(d:Int)-1074⟩
    (-324 ≤ a.exponent ∧ a.exponent ≤ 308) := by
  dsimp only
  split <;> simp only <;> omega

theorem significant_exponent (m : Magnitude) (positive : m ≠ 0) (f : Nat) :
    -324 ≤ (significant m f).exponent ∧ (significant m f).exponent ≤ 308 := by
  let d := decade (scaled m) 0 11
  refine exponent_range d f (nearest (scaled m * 10^f) (10^d)) (decade_limits m positive) ?_
  intro top
  rw [top]
  exact no_top_carry (n:=scaled m) (f:=f) (k:=1382) (scaled_limits m positive).2

end Ecma262.Runtime.NumberFormat
