module

public import Ecma262.CollectionCost.Scan

@[expose] public section

namespace Ecma262.CollectionCost
open ValueDomain Number

variable {α : Type}

/-- Exact time in half units for a uniform successful search in a
dense list. The value at zero is immaterial to the asymptotic condition. -/
def uniform : Average where
  time n := Real.boundary (if n = 0 then 0 else (↑n + 1) * (scale : Int))
  nonnegative n := by
    rw [Real.ofInt,Real.ofTicks,Real.boundary_le]
    simp only [Int.mul_zero,Int.zero_mul,Real.boundary]
    split
    · exact Int.le_refl _
    exact Int.mul_nonneg (by omega) (by omega)

theorem threshold {n : Nat} (hn : 0 < n) (m : Nat) :
    uniform.time n < Real.ofInt m ↔ n+1 < 2*m := by
  rw [Real.ofInt,Real.ofTicks,Real.lt_boundary]
  change (if n = 0 then 0 else (↑n + 1) * (scale : Int)) < 2 * (↑m * (scale : Int)) ↔ _
  rw [ite_eq_right (Nat.ne_of_gt hn),← Int.mul_assoc,Int.mul_lt_mul_right Real.scale_pos]
  omega

/-- All strict integer bounds on the mean agree with exact division
of the total by the positive sample count, without binary64 rounding. -/
theorem measured (v : α) {n : Nat} (hn : 0 < n) (m : Nat) :
    uniform.time n < Real.ofInt m ↔ (costs v n).sum < m * (costs v n).length := by
  rw [threshold hn,sample_count,← Nat.mul_lt_mul_right hn,← triangular v n,
    Nat.mul_assoc, Nat.mul_lt_mul_left (by decide : 0 < 2)]

theorem linear_scan : ¬Sublinear uniform := by
  intro fast
  obtain ⟨b,h⟩ := fast 2 (by decide)
  have bad := (threshold (Nat.succ_pos b) _).mp (h (b+1) (by omega))
  omega

/-- The mean is genuinely the half-integer (n+1)/2. Multiplying by
the full count gives exactly the sum of observed probe times. -/
theorem mean_exact (v : α) (n : Nat) :
    (uniform.time n).halves * (n : Int) = (Real.ofInt (costs v n).sum).halves := by
  by_cases z : n = 0
  · subst n; simp [Real.ofInt,Real.ofTicks,Real.boundary,costs]
  change (if n = 0 then 0 else (↑n + 1) * (scale : Int)) * ↑n =
    2 * (↑(costs v n).sum * (scale : Int))
  rw [ite_eq_right z, Int.mul_right_comm,← Int.mul_assoc]
  have total := congrArg (fun z : Nat => (z : Int)) (triangular v n)
  simp only [Int.natCast_mul,Int.natCast_add] at total
  exact congrArg (fun z : Int => z * (scale : Int)) total.symm

end Ecma262.CollectionCost
