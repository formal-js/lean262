module

public import Ecma262.ValueDomain.Sqrt.Implementation
public import Ecma262.ExponentiationProof

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.ValueDomain.IntegerRounding
open Number (scale ticks signed roundTicks round_ticks_identity)
set_option exponentiation.threshold 2200

def magnitude (mode : Math.Mode) (s : Bool) (t d : Nat) : Nat :=
  let q := t/d
  let r := t%d
  let up := match mode with
    | .floor => s && r != 0
    | .ceil => !s && r != 0
    | .trunc => false
    | .round => decide (2*r > d) || (!s && 2*r == d)
  if up then q+1 else q

def result (mode : Math.Mode) (s : Bool) (m : Magnitude) : Int :=
  signed s (magnitude mode s (ticks m) scale)

theorem unchanged (mode : Math.Mode) (n : Number)
    (h : n.isFinite = false ∨ n.isIntegral = true) : Math.integerValue mode n = n := by
  cases n with
  | nan | inf => rfl
  | finite s m =>
    simp only [Number.isFinite,Bool.true_eq_false,false_or,Number.isIntegral,beq_iff_eq] at h
    have cancel := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)
    have p : 0 < scale := Nat.pow_pos (by decide)
    have e := Nat.ne_of_gt p
    cases mode <;> simp [Math.integerValue,h,cancel,round_ticks_identity,Ne.symm e]

theorem chosen_bound (mode : Math.Mode) (s : Bool) (m : Magnitude)
    (h : (Number.finite s m).isIntegral ≠ true) :
    magnitude mode s (ticks m) scale ≤ 2^53 := by
  have small : ticks m < 2^53*scale := by
    apply Nat.lt_of_not_ge
    intro large
    exact h ((Number.Power.integral_iff _).mpr (Number.Power.large_even s m large).1)
  have p : 0 < scale := Nat.pow_pos (by decide)
  have lt := (Nat.div_lt_iff_lt_mul p).mpr small
  cases mode <;> simp only [magnitude] <;> split <;> first | exact lt | exact Nat.le_of_lt lt

theorem zero_or_ofInt (mode : Math.Mode) (s : Bool) (m : Magnitude) :
    Math.integerValue mode (.finite s m) =
      if result mode s m = 0 then .finite s 0 else .ofInt (result mode s m) := by
  let a := magnitude mode s (ticks m) scale
  change roundTicks s (a*scale) 1 (by decide) = if signed s a = 0 then .finite s 0 else .ofInt (signed s a)
  by_cases z : a = 0
  · have e : signed s a = 0 := by cases s <;> simp [signed,z]
    rw [ite_eq_left e,z,Nat.zero_mul]
    exact Number.round_zero _ _ _
  have sign : decide (signed s a < 0) = s := by cases s <;> simp [signed] <;> omega
  have nz : signed s a ≠ 0 := by cases s <;> simp [signed,z]
  have mag : (signed s a).natAbs = a := by cases s <;> simp [signed]
  rw [ite_eq_right nz,Number.ofInt,sign,mag]

theorem result_integral_exact (mode : Math.Mode) (s : Bool) (m : Magnitude)
    (h : (Number.finite s m).isIntegral = true) : result mode s m = (Number.finite s m).intForBits := by
  simp only [Number.isIntegral,beq_iff_eq] at h
  have p : 0 < scale := Nat.pow_pos (by decide)
  have ne : (0:Nat) ≠ scale := Nat.ne_of_lt p
  cases mode <;> simp [result,magnitude,Number.intForBits,h,ne]

theorem result_value (mode : Math.Mode) (s : Bool) (m : Magnitude) :
    mathematical (.number (Math.integerValue mode (.finite s m))) =
      some (.ofInt (result mode s m)) := by
  by_cases h : (Number.finite s m).isIntegral = true
  · rw [result_integral_exact mode _ _ h,unchanged _ _ (.inr h)]
    exact integral_value _ h
  rw [zero_or_ofInt]
  split
  next z => rw [z]; exact signed_zero _
  apply ofInt_representable
  have mag : ∀ n : Nat, (signed s n).natAbs = n := fun n => by cases s <;> simp [signed]
  rw [result,mag]
  exact chosen_bound _ _ _ h

theorem integral_output (mode : Math.Mode) (s : Bool) (m : Magnitude) :
    (Math.integerValue mode (.finite s m)).isIntegral = true :=
  (integral_iff _).mpr ⟨_,result_value mode s m⟩

/-- Distance is measured in exact ticks. Both midpoint inequalities
are included to give ties to the integer nearer positive infinity. -/
def RoundWindow (a d z : Int) : Prop :=
  (2*z-1)*d ≤ 2*a ∧ 2*a < (2*z+1)*d

private theorem step_bounds (s : Bool) (t d : Nat) (hd : 0 < d) :
    let a := signed s t
    let f := signed s (magnitude .floor s t d)
    let c := signed s (magnitude .ceil s t d)
    let z := signed s (magnitude .round s t d)
    (f*d ≤ a ∧ a < (f+1)*d) ∧ ((c-1)*d < a ∧ a ≤ c*d) ∧ RoundWindow a d z := by
  have h : (↑(t/d : Nat) : Int)*d + (↑(t%d : Nat):Int) = t := by
    rw [← Int.natCast_mul,← Int.natCast_add,Nat.mul_comm,Nat.div_add_mod]
  have lt := Nat.mod_lt t hd
  cases s <;> simp only [magnitude,signed,RoundWindow,Bool.false_eq_true,ite_false,ite_true,
      Bool.not_false,Bool.not_true,Bool.false_and,Bool.true_and,bne_iff_ne,decide_eq_true_eq,
      Bool.or_eq_true,beq_iff_eq,or_false] <;>
    split <;> split <;>
    simp only [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.sub_mul,Int.neg_mul,
      Int.one_mul, Int.mul_assoc] <;> omega


theorem floor (s : Bool) (m : Magnitude) : result .floor s m = (finite s m).floor := by
  have h := (step_bounds s (ticks m) scale (Nat.pow_pos (by decide))).1
  rw [finite,floor_ticks]
  exact Int.le_antisymm ((Int.le_ediv_iff_mul_le Real.scale_pos).mpr h.1)
    (Int.le_of_lt_add_one ((Int.ediv_lt_iff_lt_mul Real.scale_pos).mpr h.2))

theorem ceil (s : Bool) (m : Magnitude) : result .ceil s m = (finite s m).ceil := by
  have ⟨l,hi⟩ := (step_bounds s (ticks m) scale (Nat.pow_pos (by decide))).2.1
  have e : -finite s m = Real.ofTicks (-signed s (ticks m)) := by
    have t := Real.ticks_sub 0 (signed s (ticks m))
    rw [Real.sub_eq_add_neg,show Real.ofTicks 0 = 0 from rfl,Real.zero_add,Int.zero_sub] at t
    exact t
  rw [Real.ceil_neg,e,floor_ticks]
  let c := result .ceil s m
  have lo : -c ≤ -signed s (ticks m) / scale := by
    rw [Int.le_ediv_iff_mul_le Real.scale_pos,Int.neg_mul]
    exact Int.neg_le_neg hi
  have up : -signed s (ticks m) / scale < -c+1 := by
    rw [Int.ediv_lt_iff_lt_mul Real.scale_pos,show -c+1 = -(c-1) by omega,Int.neg_mul]
    exact Int.neg_lt_neg l
  change c = _
  omega

theorem trunc (s : Bool) (m : Magnitude) : result .trunc s m = (finite s m).truncate :=
  intForBits_truncate (.finite s m) _ (finite_value ..)

theorem round_window (s : Bool) (m : Magnitude) :
    RoundWindow (signed s (ticks m)) scale (result .round s m) :=
  (step_bounds s (ticks m) scale (Nat.pow_pos (by decide))).2.2

theorem RoundWindow.nearest {a d z : Int} (p : 0 < d) (h : RoundWindow a d z) (k : Int) :
    (a-z*d).natAbs < (a-k*d).natAbs ∨ ((a-z*d).natAbs = (a-k*d).natAbs ∧ k ≤ z) := by
  simp only [RoundWindow,Int.add_mul,Int.sub_mul,Int.one_mul,Int.mul_assoc] at h
  rcases Int.lt_trichotomy k z with l|e|g
  · have step := Int.mul_le_mul_of_nonneg_right (show k+1 ≤ z by omega) (Int.le_of_lt p)
    rw [Int.add_mul,Int.one_mul] at step
    omega
  · exact .inr ⟨by rw [e],Int.le_of_eq e⟩
  have step := Int.mul_le_mul_of_nonneg_right (show z+1 ≤ k by omega) (Int.le_of_lt p)
  rw [Int.add_mul,Int.one_mul] at step
  omega

/-- The integral result minimizes the exact distance over all integers,
including comparison with integers outside the binary64 range. In case
of equal distances the returned integer is the greater one. -/
theorem round_nearest (s : Bool) (m : Magnitude) (k : Int) :
    let d := fun i : Int => (signed s (ticks m) - i * scale).natAbs
    let z := result .round s m
    d z < d k ∨ (d z = d k ∧ k ≤ z) :=
  (round_window s m).nearest Real.scale_pos k

/-- Integer rounding uses the original sign when the output is zero. -/
theorem round_negative_zero (m : Magnitude) (h : 2*ticks m ≤ scale) :
    Math.integerValue .round (.finite true m) = .negZero := by
  have lt : ticks m < scale := by have p : 0 < scale := Nat.pow_pos (by decide);omega
  have no : ¬2*ticks m > scale := Nat.not_lt_of_ge h
  have z : result .round true m = 0 := by
    simp [result,signed,magnitude,Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt,no]
  rw [zero_or_ofInt,ite_eq_left z]
  rfl

theorem round_positive_zero (m : Magnitude) (h : 2*ticks m < scale) :
    Math.integerValue .round (.finite false m) = .zero := by
  have lt : ticks m < scale := by omega
  have no : ¬2*ticks m > scale := by omega
  have ne : 2*ticks m ≠ scale := Nat.ne_of_lt h
  have z : result .round false m = 0 := by
    simp [result,signed,magnitude,Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt,no,ne]
  rw [zero_or_ofInt,ite_eq_left z]
  rfl


theorem ticks_abs (a : Int) : (Real.ofTicks a).abs = Real.ofTicks a.natAbs := by
  by_cases neg : a < 0
  · have l : Real.ofTicks a < 0 := by
      change Real.boundary (2*a) < Real.boundary 0
      rw [Real.boundary_order]; omega
    rw [Real.abs_negative l,show (a.natAbs:Int) = -a by omega]
    have h := Real.ticks_sub 0 a
    rwa [Real.sub_eq_add_neg,show Real.ofTicks 0 = 0 from rfl,Real.zero_add,Int.zero_sub] at h
  have g : 0 ≤ Real.ofTicks a := by
    change Real.boundary 0 ≤ Real.boundary (2*a)
    rw [Real.boundary_le]
    change 0 ≤ (2*a : Int)
    omega
  rw [Real.abs_nonnegative g,show (a.natAbs:Int) = a by omega]

theorem nearest_real (s : Bool) (m : Magnitude) (k : Int) :
    let d := fun i : Int => (finite s m - Real.ofInt i).abs
    let z := result .round s m
    d z < d k ∨ (d z = d k ∧ k ≤ z) := by
  have e (i : Int) : (finite s m - Real.ofInt i).abs =
      Real.ofTicks (signed s (ticks m) - i*scale).natAbs := by
    rw [finite,Real.ofInt,Real.ticks_sub,ticks_abs]
  simp only [e,Real.ofTicks,Real.boundary_order,Real.boundary_eq]
  have h := round_nearest s m k
  dsimp only at h
  omega

theorem ceil_negative_zero (m : Magnitude) (h : ticks m < scale) :
    Math.integerValue .ceil (.finite true m) = .negZero := by
  have z : result .ceil true m = 0 := by simp [result,signed,magnitude,Nat.div_eq_of_lt h]
  rw [zero_or_ofInt,ite_eq_left z]; rfl

theorem floor_positive_zero (m : Magnitude) (h : ticks m < scale) :
    Math.integerValue .floor (.finite false m) = .zero := by
  have z : result .floor false m = 0 := by simp [result,signed,magnitude,Nat.div_eq_of_lt h]
  rw [zero_or_ofInt,ite_eq_left z]; rfl

theorem trunc_signed_zero (s : Bool) (m : Magnitude) (h : ticks m < scale) :
    Math.integerValue .trunc (.finite s m) = .finite s 0 := by
  have z : result .trunc s m = 0 := by simp [result,signed,magnitude,Nat.div_eq_of_lt h]
  rw [zero_or_ofInt,ite_eq_left z]

end Ecma262.ValueDomain.IntegerRounding
