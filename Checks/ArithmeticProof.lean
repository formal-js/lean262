import Ecma262.ArithmeticProof

namespace Checks.ArithmeticProof
open Ecma262 Ecma262.Number
set_option exponentiation.threshold 2200
set_option maxRecDepth 8192

def largest : Magnitude := ⟨2047*2^52-1,by decide⟩
def tiny : Number := .finite false 1
def two : Number := .finite false ⟨1024*2^52,by decide⟩
def half : Number := .finite false ⟨1022*2^52,by decide⟩

example (x y : Number) :
    AddResult x y (add x y) ∧ SubtractResult x y (subtract x y) ∧
    MultiplyResult x y (multiplySteps x y) ∧ DivideResult x y (divide x y) ∧
    RemainderResult x y (remainder x y) :=
  ⟨(add_iff _ _ _).mpr rfl,(subtract_iff _ _ _).mpr rfl,(multiply_steps_iff _ _ _).mpr rfl,
    (divide_iff _ _ _).mpr rfl,(remainder_iff _ _ _).mpr rfl⟩

/-- Number::multiply's numbered steps and IEEE multiplication agree on
every pair, including (+0, −1) in either order. -/
example (x y : Number) : MultiplyResult x y (multiply x y) := multiply_ieee_agrees x y

example : MultiplyResult zero one.unaryMinus negZero ∧ MultiplyResult one.unaryMinus zero negZero := by
  rw [multiply_steps_iff,multiply_steps_iff]
  decide +kernel

example : ¬ MultiplyResult one.unaryMinus zero zero := by
  rw [multiply_steps_iff]
  decide +kernel

example : multiplySteps zero one = zero ∧ multiplySteps one negZero = negZero ∧
    multiplySteps zero negZero = negZero ∧ multiplySteps negZero tiny.unaryMinus = zero := by decide

example : multiplySteps negZero one.unaryMinus = zero ∧
    multiplySteps negZero zero = negZero ∧ multiplySteps negZero negZero = zero := by decide

example : add negZero negZero = negZero ∧ add negZero zero = zero ∧
    subtract negZero zero = negZero ∧ subtract negZero negZero = zero := by decide +kernel

example : divide negZero zero = .nan ∧ divide one negZero = .inf true ∧
    divide negZero (.inf true) = zero ∧ divide (.inf true) negZero = .inf false := by decide

example : add (.inf false) (.inf true) = .nan ∧ subtract (.inf true) (.inf true) = .nan ∧
    multiplySteps (.inf true) zero = .nan ∧ remainder (.inf false) one = .nan ∧
    remainder (.finite true largest) (.inf true) = .finite true largest := by decide

example (x : Number) : add x .nan = .nan ∧ subtract .nan x = .nan ∧
    multiplySteps x .nan = .nan ∧ divide x .nan = .nan ∧ remainder .nan x = .nan := by
  cases x <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

example : add (.finite false largest) (.finite false largest) = .inf false ∧
    subtract (.finite true largest) (.finite false largest) = .inf true ∧
    multiplySteps (.finite true largest) two = .inf true ∧
    divide (.finite false largest) tiny = .inf false := by decide +kernel

example : multiplySteps tiny half.unaryMinus = negZero ∧ divide tiny two = zero ∧
    divide (.finite true 3) two = .finite true 2 ∧
    divide tiny.unaryMinus (.finite false largest) = negZero := by decide +kernel

example : remainder (.finite true largest) tiny = negZero ∧
    remainder (.finite true 5) (.finite true 3) = .finite true 2 ∧
    remainder (.finite false 5) (.finite true 3) = .finite false 2 := by decide +kernel

end Checks.ArithmeticProof
