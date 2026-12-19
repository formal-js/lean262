module

public import Ecma262.ValueDomain.Sqrt.Grid

@[expose] public section

namespace Ecma262.ValueDomain.LogConstants
open Real Number.Rounding
set_option exponentiation.threshold 2200

/-- A dyadic midpoint is expressed in half-ticks. A closed mathematical
enclosure strictly inside the neighboring midpoints certifies one
binary64 result for every real in the enclosure. -/
theorem interior {x : Real} {m : Magnitude} (nonzero : 0 < m.val)
    (lo : boundary (↑(grid (m.val-1) + grid m.val : Nat)) < x)
    (hi : x < boundary (↑(grid m.val + grid (m.val+1) : Nat))) :
    x.toNumber = .finite false m := by
  rw [← classifier_gt] at lo
  rw [← classifier_lt] at hi
  have pos : 0 < x.classifier := by omega
  have below : 2*(grid (m.val-1) + grid m.val) < x.classifier.natAbs := by omega
  have above : x.classifier.natAbs < 2*(grid m.val + grid (m.val+1)) := by omega
  have h : Best x.classifier.natAbs 4 m.val := by
    refine ⟨Nat.le_of_lt m.isLt,?_⟩
    intro k _ ne
    left
    unfold distance
    rcases Nat.lt_or_gt_of_ne ne with a|a
    · have := grid_mono (show k ≤ m.val-1 by omega)
      have := grid_strict a
      omega
    have := grid_mono (show m.val+1 ≤ k by omega)
    have := grid_strict a
    omega
  have e := h.unique (rank_best _ _ (by decide))
  have fits : m.val < limit := m.isLt
  have r : rank x.classifier.natAbs 4 = m.val := by omega
  have s : decide (x.classifier < 0) = false := by simp [Int.not_lt_of_ge (Int.le_of_lt pos)]
  rw [Real.toNumber,s]
  change (if h : rank x.classifier.natAbs 4 < limit then
    Number.finite false ⟨rank x.classifier.natAbs 4,h⟩ else Number.inf false) = _
  rw [r,dite_eq_left fits]

def unit : Nat := 2 * Number.scale

theorem unit_positive : 0 < (unit : Int) := by
  rw [unit,Int.natCast_mul]
  exact Int.mul_pos (by decide) scale_pos

theorem scaled_boundary (k : Nat) : boundary k * ofInt unit = ofInt k := by
  rw [unit,Int.natCast_mul]
  exact boundary_scale _

theorem between {x : Real} {a b : Nat} {d e : Nat} (m : Magnitude) (nz : 0 < m.val)
    (hd : 0 < d) (he : 0 < e)
    (lower : ofInt a ≤ x * ofInt d) (upper : x * ofInt e ≤ ofInt b)
    (l : (grid (m.val-1)+grid m.val) * d < a * unit)
    (h : b * unit < (grid m.val+grid (m.val+1)) * e) : x.toNumber = .finite false m := by
  have pd : 0 < ofInt d := (ofInt_lt 0 _).mpr (by omega)
  have pe : 0 < ofInt e := (ofInt_lt 0 _).mpr (by omega)
  have pu : 0 < ofInt unit := (ofInt_lt 0 _).mpr unit_positive
  have swap (x y z : Real) : x*y*z = x*z*y := by rw [mul_assoc,mul_comm y,mul_assoc]
  apply interior nz
  · rw [← mul_lt_iff pd,← mul_lt_iff pu,swap (boundary ..),scaled_boundary,ofInt_product]
    apply lt_of_lt_of_le _ (mul_le_mul_nonneg lower (.inl pu))
    rw [ofInt_product,ofInt_lt,← Int.natCast_mul,← Int.natCast_mul]
    exact Int.ofNat_lt.mpr l
  rw [← mul_lt_iff pe,← mul_lt_iff pu,swap (boundary ..),scaled_boundary,ofInt_product]
  apply lt_of_le_of_lt (mul_le_mul_nonneg upper (.inl pu))
  rw [ofInt_product,ofInt_lt,← Int.natCast_mul,← Int.natCast_mul]
  exact Int.ofNat_lt.mpr h

theorem reciprocal {x : Real} {a b : Nat} {d e : Nat} (p : 0 < x)
    (lower : ofInt a ≤ x * ofInt d) (upper : x * ofInt e ≤ ofInt b) :
    let y := divide 1 x (ne_of_pos p)
    ofInt e ≤ y * ofInt b ∧ y * ofInt a ≤ ofInt d := by
  let y := divide 1 x (ne_of_pos p)
  have pos : 0 ≤ y := .inl (positive_ratio zero_lt_one p)
  have lo := mul_le_mul_left_nonneg pos lower
  have hi := mul_le_mul_left_nonneg pos upper
  have eq : y*x = 1 := divide_mul ..
  rw [← mul_assoc,eq,one_mul] at lo hi
  exact ⟨hi,lo⟩

end Ecma262.ValueDomain.LogConstants
