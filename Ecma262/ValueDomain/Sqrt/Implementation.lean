module

public import Ecma262.ValueDomain.Sqrt.Grid
public import Ecma262.Runtime.MathMethods

@[expose] public section

namespace Ecma262.ValueDomain.SquareRoot
open Number
set_option exponentiation.threshold 2200

theorem input_nonneg (m : Magnitude) : 0 ≤ finite false m := by
  change Real.boundary 0 ≤ Real.boundary (2 * (ticks m : Int))
  rw [Real.boundary_le]
  change (0:Int) ≤ 2 * (ticks m : Int)
  omega

theorem input_pos (m : Magnitude) (h : m ≠ 0) : 0 < finite false m := ValueDomain.finite_pos h

theorem negative_input (m : Magnitude) (h : m ≠ 0) : finite true m < 0 := by
  change Real.boundary (2 * -(ticks m : Int)) < Real.boundary 0
  rw [Real.boundary_order]
  have := ticks_positive m h
  omega

/-- The last step of Math.sqrt, after ToNumber and the special cases.
No floating-point approximation of the mathematical root is interposed. -/
theorem positive (m : Magnitude) (h : m ≠ 0) :
    Math.sqrtValue (.finite false m) =
      ((finite false m).sqrt (input_nonneg m)).toNumber := by
  have r := round_root (u := ticks m) (Real.sqrt_nonneg (finite false m) (input_nonneg m))
    (Real.sqrt_sq _ _)
  simp only [Math.sqrtValue,ite_eq_right h,Bool.false_eq_true,ite_false]
  exact r

theorem finite_spec (n : Number) (x : Real) (mx : mathematical (.number n) = some x)
    (pos : 0 < x) : Math.sqrtValue n = (Real.sqrt x (.inl pos)).toNumber := by
  cases n with
  | finite s m =>
    by_cases h : m = 0
    · subst m
      rw [signed_zero] at mx
      cases mx
      exact False.elim (Real.lt_irrefl _ pos)
    cases s
    · cases mx; exact positive m h
    · cases mx; exact False.elim (Real.lt_irrefl _ (Real.lt_trans pos (negative_input m h)))
  | _ => contradiction

/-- Pointwise specification with negative zero retained as the original
Number. It has the same mathematical value as positive zero. -/
noncomputable def specified : Number → Number
  | .nan => .nan
  | .inf true => .nan
  | .inf false => .inf false
  | .finite s m =>
    if m = 0 then .finite s m
    else if s then .nan else ((finite false m).sqrt (input_nonneg m)).toNumber

theorem correct (n : Number) : Math.sqrtValue n = specified n := by
  cases n with
  | nan => rfl
  | inf neg => cases neg <;> rfl
  | finite s m =>
    simp only [specified]
    by_cases h : m = 0
    · simp only [Math.sqrtValue,ite_eq_left h]
    cases s
    · simp only [ite_eq_right h,Bool.false_eq_true,ite_false]
      exact positive m h
    simp only [Math.sqrtValue,ite_eq_right h,ite_true]

theorem after_toNumber (cfg : RealmOptions) (x : Value) :
    Math.sqrt cfg x = Math.lift1 specified cfg x := by
  rw [Math.sqrt,funext correct]

theorem runtime (r : Runtime.Realm) (args : List Value) :
    Runtime.mathMethod r .sqrt args =
      Runtime.mathNumber (Math.lift1 specified r.options (Runtime.argument args 0)) :=
  congrArg Runtime.mathNumber (after_toNumber ..)

theorem sqrt2 : Math.constant .sqrt2 =
    ((Real.ofInt 2).sqrt (.inl ((Real.ofInt_lt 0 2).mpr (by decide)))).toNumber := by
  exact finite_spec (Number.ofInt 2) (Real.ofInt 2) (ofInt_representable 2 (by decide))
    ((Real.ofInt_lt 0 2).mpr (by decide))

theorem sqrtHalf : Math.constant .sqrt1_2 =
    ((Real.divide 1 (.ofInt 2) (Real.ofInt_nonzero (by decide))).sqrt
      (.inl (Real.positive_ratio Real.zero_lt_one ((Real.ofInt_lt 0 2).mpr (by decide))))).toNumber := by
  apply finite_spec (.finite false 0x3fe0000000000000)
  · rw [finite_value]
    apply congrArg some
    symm
    apply Real.divide_unique
    change (Real.boundary (2*(ticks 0x3fe0000000000000 : Int))) * Real.ofInt 2 = Real.ofInt 1
    rw [Real.boundary_mul, Real.ofInt, Real.ofTicks]
    exact congrArg Real.boundary (by decide)
  exact Real.positive_ratio Real.zero_lt_one ((Real.ofInt_lt 0 2).mpr (by decide))

end Ecma262.ValueDomain.SquareRoot
