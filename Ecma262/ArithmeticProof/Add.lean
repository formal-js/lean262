module

public import Ecma262.ArithmeticProof.Remainder

@[expose] public section

namespace Ecma262.Number
open Arithmetic
set_option exponentiation.threshold 2200

theorem NumberFor.value_iff (h : NumberFor a d x) (z : Number) :
    NumberFor a d z ↔ z = x :=
  ⟨fun ok => ok.unique h,fun eq => eq.symm ▸ h⟩

/-- A finite Number has real value numerator / 2^1074. Both encodings
of zero have mathematical numerator zero. -/
abbrev numerator (a : Bool) (m : Magnitude) := signed a (ticks m)

theorem negate_numerator (a : Bool) (m : Magnitude) : numerator (!a) m = -numerator a m := by
  cases a <;> simp [numerator,signed]

/-- Specification equations for Number::add. The only zero sum which
bypasses mathematical rounding is −0 plus −0. -/
def AddResult (x y z : Number) : Prop :=
  match x,y with
  | .nan,_ | _,.nan => z = .nan
  | .inf a,.inf b => z = (if a ≠ b then .nan else x)
  | .inf _,_ => z = x
  | _,.inf _ => z = y
  | .finite a m,.finite b n =>
    if a ∧ b ∧ m = 0 ∧ n = 0 then z = negZero
    else NumberFor (numerator a m + numerator b n) scale z

theorem add_iff (x y z : Number) : AddResult x y z ↔ z = add x y := by
  cases x <;> cases y <;> try rfl
  · rename_i a b
    cases a <;> cases b <;> rfl
  rename_i a m b n
  simp only [AddResult]
  split
  next both =>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := both
    have exact : add (.finite true 0) (.finite true 0) = negZero := by
      simp only [add,ticks_zero,show signed true 0 = 0 by rfl,Int.add_zero,Int.natAbs_zero]
      exact round_zero true _ _
    rw [exact]
  next other => exact (finite_add a b m n other).value_iff z

/-- Specification equations for subtraction, written as a difference
of the exact mathematical values. The negative-zero case is −0 − (+0). -/
def SubtractResult (x y z : Number) : Prop :=
  match x,y with
  | .nan,_ | _,.nan => z = .nan
  | .inf a,.inf b => z = (if a = b then .nan else x)
  | .inf _,_ => z = x
  | _,.inf b => z = .inf (!b)
  | .finite a m,.finite b n =>
    if a ∧ b = false ∧ m = 0 ∧ n = 0 then z = negZero
    else NumberFor (numerator a m - numerator b n) scale z

theorem subtract_add (x y z : Number) : SubtractResult x y z ↔ AddResult x y.unaryMinus z := by
  cases x <;> cases y <;> try rfl
  · rename_i a b
    cases a <;> cases b <;> rfl
  simp [SubtractResult,AddResult,unaryMinus,negate_numerator,Int.sub_eq_add_neg]

theorem subtract_iff (x y z : Number) : SubtractResult x y z ↔ z = subtract x y :=
  (subtract_add x y z).trans (add_iff x y.unaryMinus z)

theorem add_cancel (a : Bool) (m : Magnitude) :
    add (.finite a m) (.finite (!a) m) = zero := by
  apply Eq.symm
  rw [← add_iff]
  simp only [AddResult,negate_numerator,Int.add_right_neg]
  cases a <;> exact zero_exact scale (Nat.pow_pos (by decide))

theorem subtract_self (a : Bool) (m : Magnitude) :
    subtract (.finite a m) (.finite a m) = zero := add_cancel a m

end Ecma262.Number
