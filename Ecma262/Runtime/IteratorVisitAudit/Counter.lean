module

public import Ecma262.TimeValues.Representation
public import Ecma262.IndexProof

@[expose] public section

namespace Ecma262.Runtime.IteratorVisitAudit
set_option exponentiation.threshold 2200
set_option maxRecDepth 8192

/-- The mathematical number of preceding iterator values and the Number
counter passed to user code diverge after the first 2^53 values. -/
def counter (i : Nat) : Number := Number.ofInt (min i (2^53) : Nat)

theorem counter_zero : counter 0 = .zero := by decide +kernel
theorem counter_one : counter 1 = .one := by decide +kernel

theorem counter_exact (i : Nat) :
    Index.At (counter i) (min i (2^53)) := by
  obtain ⟨m,exact⟩ := Index.representable (min i (2^53)) (Nat.min_le_right ..)
  exact ⟨m,Index.exact_integer exact,exact⟩

theorem saturated {i : Nat} (large : 2^53 ≤ i) :
    counter i = .ofInt (2^53) := by
  rw [counter,Nat.min_eq_right large]; rfl

/-- A binary64 increment, including the exact tie rounded back down
to 2^53. The iterator may keep producing arbitrarily many values. -/
theorem counter_succ (i : Nat) : (counter i).add .one = counter (i+1) := by
  by_cases small : i < 2^53
  · rw [counter,counter,Nat.min_eq_left (Nat.le_of_lt small),Nat.min_eq_left small,
      show Number.one = .ofInt 1 by decide +kernel]
    exact Date.Exact.add i 1 (by omega) (by decide)
  · rw [saturated (Nat.le_of_not_gt small),saturated (by omega)]
    decide +kernel

end Ecma262.Runtime.IteratorVisitAudit
