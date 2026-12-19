module

public import Ecma262.Runtime.JobSchedule

@[expose] public section

namespace Ecma262.Runtime.ScheduleAudit
open JobSchedule
set_option exponentiation.threshold 2200

/-- Discrete host timestamps suffice for *existence*. This particular
host can wait longer than any finite binary64 delay between successive
observations. No extra deadline or maximum clock resolution is imposed. -/
def stride : Nat := (2^52 + 2^52) * 2^2046

theorem finite_bound (m : Magnitude) : Number.ticks m ≤ stride := by
  have lt := m.isLt
  unfold Number.ticks stride
  dsimp only
  split
  · have base : 1 ≤ 2^2046 := Nat.pow_pos (by decide)
    exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ base)
  · apply Nat.mul_le_mul (by omega)
    exact Nat.pow_le_pow_right (by decide) (by omega)

def clock (n : Nat) : Time := .ofTicks (n * stride)

theorem sum (i j k : Nat) : scaled (clock (i+j)) k = scaled (clock i) k + scaled (clock j) k := by
  induction k with
  | zero => simp only [scaled,clock,Memory.Waiters.Time.ofTicks,Nat.add_mul,Nat.mul_add]
  | succ k ih =>
    rw [scaled,scaled,scaled,ih,Nat.mul_add]
    rfl

theorem monotone (i : Nat) : AtMost (clock i) (clock (i+1)) :=
  fun n => by rw [sum]; omega

theorem delayed {i j : Nat} (earlier : i < j) (d : Number) (ok : ValidDelay d) :
    AfterDelay (clock i) (clock j) d := by
  refine ⟨ok,clock (j-i),?_,?_⟩
  · intro n
    have eq := sum i (j-i) n
    rw [Nat.add_sub_of_le (Nat.le_of_lt earlier)] at eq
    omega
  · cases d with
    | nan | inf => cases ok.1
    | finite sign m =>
      cases sign
      · exact Nat.mul_le_mul_left 2 (Nat.le_trans (finite_bound m) (Nat.le_mul_of_pos_left _ (by omega)))
      · trivial

end Ecma262.Runtime.ScheduleAudit
