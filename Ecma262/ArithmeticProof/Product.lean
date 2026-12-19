module

public import Ecma262.ArithmeticProof.Finite

@[expose] public section

namespace Ecma262.Number
set_option exponentiation.threshold 2200

theorem ticks_zero : ticks 0 = 0 := rfl

theorem round_zero (neg : Bool) (d : Nat) (hd : 0 < d) :
    roundTicks neg 0 d hd = .finite neg 0 :=
  (roundTicks_zero_iff neg 0 d hd).mpr (Nat.zero_le _)

theorem multiply_zero_left (a b : Bool) (n : Magnitude) :
    multiply (.finite a 0) (.finite b n) = .finite (a ^^ b) 0 := by
  simp only [multiply,ticks_zero,Nat.zero_mul]
  exact round_zero _ _ _

theorem multiply_zero_right (a b : Bool) (m : Magnitude) :
    multiply (.finite a m) (.finite b 0) = .finite (a ^^ b) 0 := by
  simp only [multiply,ticks_zero,Nat.mul_zero]
  exact round_zero _ _ _

/-- The numbered steps of Number::multiply agree with IEEE 754
multiplication on every pair of Numbers. A zero operand of either sign
gives the zero whose sign is the exclusive or of the operand signs. -/
theorem multiply_steps_eq (x y : Number) : multiplySteps x y = multiply x y := by
  cases x <;> cases y <;> try rfl
  rename_i a m b n
  by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> cases a <;> cases b <;>
    simp [multiplySteps,hm,hn,unaryMinus,multiply_zero_left,multiply_zero_right]

namespace Arithmetic

theorem zero_exact (d : Nat) (hd : 0 < d) : NumberFor 0 d zero := by
  apply (rational_iff _ _ hd _).mpr
  exact round_zero false d hd

/-- The final step of the published algorithm. The earlier steps have
handled every zero operand. Both input denominators are 2^1074. -/
theorem product_final (a b : Bool) (m n : Magnitude) (left : m ≠ 0) (right : n ≠ 0) :
    NumberFor (signed a (ticks m) * signed b (ticks n)) (scale*scale)
      (multiplySteps (.finite a m) (.finite b n)) := by
  rw [multiplySteps,ite_eq_right left,ite_eq_right right]
  exact finite_multiply a b m n left right

end Arithmetic

end Ecma262.Number
