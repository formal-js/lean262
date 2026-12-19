module

public import Ecma262.ArithmeticProof.Add

@[expose] public section

namespace Ecma262.Number
open Arithmetic
set_option exponentiation.threshold 2200

/-- Number::multiply, numbered steps of the pinned draft. In the last
branch the two mathematical values are each numerator / scale. -/
def MultiplyResult (x y z : Number) : Prop :=
  match x,y with
  | .nan,_ | _,.nan => z = .nan
  | .inf _,.inf b => z = (if b then x.unaryMinus else x)
  | .inf _,.finite b n => z = (if n = 0 then .nan else if b then x.unaryMinus else x)
  | .finite a m,.inf _ => z = (if m = 0 then .nan else if a then y.unaryMinus else y)
  | .finite a m,.finite b n =>
    if m = 0 then z = (if b then x.unaryMinus else x)
    else if n = 0 then z = (if a then y.unaryMinus else y)
    else NumberFor (numerator a m * numerator b n) (scale*scale) z

theorem multiply_steps_iff (x y z : Number) : MultiplyResult x y z ↔ z = multiplySteps x y := by
  cases x <;> cases y <;> try rfl
  · rename_i a b
    cases a <;> cases b <;> rfl
  · rename_i a b n
    cases a <;> cases b <;> rfl
  · rename_i a m b
    cases a <;> cases b <;> rfl
  rename_i a m b n
  simp only [MultiplyResult]
  split
  next left => rw [multiplySteps,ite_eq_left left]
  next left =>
    split
    next right => rw [multiplySteps,ite_eq_right left,ite_eq_left right]
    next right => exact (product_final a b m n left right).value_iff z

/-- IEEE multiplication satisfies the numbered steps for every pair of
Numbers, including every signed zero. -/
theorem multiply_ieee_agrees (x y : Number) : MultiplyResult x y (multiply x y) := by
  rw [multiply_steps_iff,multiply_steps_eq]

/-- Number value of the exact quotient of two signed integer numerators.
The powers of 2^1074 in the two finite operands have cancelled. -/
def QuotientFor (x y : Int) (z : Number) : Prop :=
  NumberFor (if y < 0 then -x else x) y.natAbs z

theorem quotient_normalized (x y : Int) :
    (if y < 0 then -x else x) * y = x * y.natAbs := by
  by_cases neg : y < 0
  · rw [ite_eq_left neg,Int.neg_mul,show (y.natAbs : Int) = -y by omega,Int.mul_neg]
  · rw [ite_eq_right neg,show (y.natAbs : Int) = y by omega]

theorem quotient_equation (a b : Bool) (m n : Magnitude) (hm : m ≠ 0) (hn : n ≠ 0) :
    QuotientFor (numerator a m) (numerator b n) (divide (.finite a m) (.finite b n)) := by
  have h := finite_divide a b m n hm hn
  have norm : (if numerator b n < 0 then -numerator a m else numerator a m) =
      signed (a ^^ b) (ticks m) := by
    have pos := ticks_positive n hn
    cases a <;> cases b <;> simp [numerator,signed,pos] <;> omega
  unfold QuotientFor
  rw [norm]
  exact (show (numerator b n).natAbs = ticks n from (Rounding.signed_rank _ _).1).symm ▸ h

/-- Number::divide. Explicit zero and infinity branches precede the
mathematical quotient, so the denominator in QuotientFor is nonzero. -/
def DivideResult (x y z : Number) : Prop :=
  match x,y with
  | .nan,_ | _,.nan | .inf _,.inf _ => z = .nan
  | .inf _,.finite b _ => z = (if b then x.unaryMinus else x)
  | .finite a _,.inf b => z = (if a = b then zero else negZero)
  | .finite a m,.finite b n =>
    if m = 0 then z = (if n = 0 then .nan else if b then x.unaryMinus else x)
    else if n = 0 then z = (if a = b then .inf false else .inf true)
    else QuotientFor (numerator a m) (numerator b n) z

theorem divide_zero_left (a b : Bool) (n : Magnitude) (hn : n ≠ 0) :
    divide (.finite a 0) (.finite b n) = .finite (a ^^ b) 0 := by
  rw [divide,dite_eq_right hn,ticks_zero,Nat.zero_mul]
  exact round_zero _ _ _

theorem divide_iff (x y z : Number) : DivideResult x y z ↔ z = divide x y := by
  cases x <;> cases y <;> try rfl
  · rename_i a b n
    cases a <;> cases b <;> rfl
  · rename_i a m b
    cases a <;> cases b <;> rfl
  rename_i a m b n
  simp only [DivideResult]
  split
  next hm =>
    subst m
    by_cases hn : n = 0
    · rw [ite_eq_left hn,divide,dite_eq_left hn,ite_eq_left rfl]
    · rw [ite_eq_right hn,divide_zero_left a b n hn]
      cases a <;> cases b <;> rfl
  next hm =>
    split
    next hn =>
      rw [divide,dite_eq_left hn,ite_eq_right hm]
      cases a <;> cases b <;> rfl
    next hn => exact NumberFor.value_iff (quotient_equation a b m n hm hn) z

/-- Number::remainder uses truncation toward zero. A zero residue from
a negative dividend is −0, even when the quotient is exact. -/
def RemainderResult (x y z : Number) : Prop :=
  match x,y with
  | .nan,_ | _,.nan | .inf _,_ => z = .nan
  | _,.inf _ => z = x
  | .finite a m,.finite b n =>
    if n = 0 then z = .nan
    else if m = 0 then z = x
    else
      let r := residue (numerator a m) (numerator b n)
      if a ∧ r = 0 then z = negZero else NumberFor r scale z

theorem remainder_iff (x y z : Number) : RemainderResult x y z ↔ z = remainder x y := by
  cases x <;> cases y <;> try rfl
  rename_i a m b n
  simp only [RemainderResult]
  by_cases hn : n = 0
  · rw [ite_eq_left hn,remainder,ite_eq_left hn]
  rw [ite_eq_right hn]
  by_cases hm : m = 0
  · subst m
    rw [ite_eq_left rfl,remainder,ite_eq_right hn,ticks_zero,Nat.zero_mod]
    rw [round_zero a 1 (by decide)]
  rw [ite_eq_right hm]
  have h := finite_remainder a b m n hn
  dsimp only [numerator] at *
  split at h
  next zero => rw [ite_eq_left zero,h]
  next nonzero =>
    rw [ite_eq_right nonzero]
    exact h.value_iff z

namespace Arithmetic
open Rounding

/-- Exact threshold tests for both extremes of the range. A tie at
either endpoint rounds to the even endpoint, including the sign of a
negative result whose magnitude underflows. -/
theorem overflow_iff (h : NumberFor z d result) :
    result = .inf (decide (z < 0)) ↔
      (grid (limit-1) + grid limit)*d ≤ 2*(z.natAbs*scale) := by
  rw [← (rational_iff _ _ h.1 _).mp h]
  exact roundTicks_inf_iff _ _ _ _

theorem underflow_iff (h : NumberFor z d result) :
    result = .finite (decide (z < 0)) 0 ↔ 2*(z.natAbs*scale) ≤ d := by
  rw [← (rational_iff _ _ h.1 _).mp h]
  exact roundTicks_zero_iff _ _ _ _

theorem multiply_thresholds (a b : Bool) (m n : Magnitude) (hm : m ≠ 0) (hn : n ≠ 0) :
    let result := multiplySteps (.finite a m) (.finite b n)
    (result = .inf (a ^^ b) ↔ (grid (limit-1)+grid limit)*scale ≤ 2*(ticks m*ticks n)) ∧
    (result = .finite (a ^^ b) 0 ↔ 2*(ticks m*ticks n) ≤ scale) := by
  have agree : multiplySteps (.finite a m) (.finite b n) = multiply (.finite a m) (.finite b n) := by
    simp [multiplySteps,hm,hn]
  intro result
  unfold result
  rw [agree]
  have pos : 0 < scale := Nat.pow_pos (by decide)
  exact ⟨roundTicks_inf_iff _ _ _ pos,roundTicks_zero_iff _ _ _ pos⟩

theorem divide_thresholds (a b : Bool) (m n : Magnitude) (hn : n ≠ 0) :
    let result := divide (.finite a m) (.finite b n)
    (result = .inf (a ^^ b) ↔ (grid (limit-1)+grid limit)*ticks n ≤ 2*(ticks m*scale)) ∧
    (result = .finite (a ^^ b) 0 ↔ 2*(ticks m*scale) ≤ ticks n) := by
  simp only [divide,dite_eq_right hn]
  have pos := ticks_positive n hn
  exact ⟨roundTicks_inf_iff _ _ _ pos,roundTicks_zero_iff _ _ _ pos⟩

end Arithmetic
end Ecma262.Number
