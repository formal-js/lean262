import Ecma262.ValueDomain.Sqrt.Exact

namespace Checks.Sqrt
open Ecma262 Ecma262.ValueDomain Ecma262.Runtime
set_option exponentiation.threshold 2200

example (r : Realm) (xs : List Value) :
    mathMethod r .sqrt xs = mathNumber (Math.lift1 SquareRoot.specified r.options (argument xs 0)) :=
  SquareRoot.runtime ..

example (r : Realm) : mathMethod r .sqrt [.bigint 4] = .raise .typeError := rfl

example (s : Bool) : Math.sqrtValue (.finite s 0) = .finite s 0 := by cases s <;> rfl

example : Math.sqrtValue .nan = .nan ∧ Math.sqrtValue (.inf true) = .nan ∧
    Math.sqrtValue (.inf false) = .inf false := ⟨rfl,rfl,rfl⟩

example (m : Magnitude) (h : m ≠ 0) : Math.sqrtValue (.finite true m) = .nan := by
  simp only [Math.sqrtValue,ite_eq_right h,ite_true]

example (n : Number) (x : Real) (h : mathematical (.number n) = some x) (p : 0 < x) :
    Math.sqrtValue n = (Real.sqrt x (.inl p)).toNumber :=
  SquareRoot.finite_spec n x h p

example (x y : Real) (h : 0 ≤ x) (p : 0 ≤ y) (e : y*y = x) :
    x.sqrt h = y := Real.sqrt_unique h p e

example (m : Magnitude) (s : Bool) (k : Int) :
    let d := fun i : Int => (finite s m - Real.ofInt i).abs
    let z := IntegerRounding.result .round s m
    d z < d k ∨ (d z = d k ∧ k ≤ z) :=
  IntegerRounding.nearest_real s m k

example : Math.integerValue .round (.finite true 0x3fe0000000000000) = .negZero :=
  IntegerRounding.round_negative_zero _ (by decide)

example : Math.integerValue .round (.finite true 0x400c000000000000) = Number.ofInt (-3) := by
  decide +kernel

example : Math.integerValue .round (.finite false 0x400c000000000000) = Number.ofInt 4 := by
  decide +kernel

example : Math.integerValue .ceil (.finite true 1) = .negZero :=
  IntegerRounding.ceil_negative_zero _ (by decide)

example : Math.integerValue .floor (.finite false 1) = .zero :=
  IntegerRounding.floor_positive_zero _ (by decide)

example : Math.integerValue .trunc (.finite true 1) = .negZero :=
  IntegerRounding.trunc_signed_zero _ _ (by decide)

example (mode : Math.Mode) (s : Bool) :
    Math.integerValue mode (.finite s 0) = .finite s 0 :=
  IntegerRounding.unchanged _ _ (.inr rfl)

example (xs : List Number) (hn : .nan ∉ xs) :
    let m := xs.foldl Math.greater (.inf true)
    m ∈ .inf true :: xs ∧ ∀ x ∈ .inf true :: xs, ¬Interval.numberLT m x :=
  MathAudit.fold_optimal true _ _ (by simp [hn])

example (xs : List Number) (hn : .nan ∉ xs) :
    let m := xs.foldl Math.lesser (.inf false)
    m ∈ .inf false :: xs ∧ ∀ x ∈ .inf false :: xs, ¬Interval.numberLT x m :=
  MathAudit.fold_optimal false _ _ (by simp [hn])

example (xs : List (Bool × Magnitude)) :
    (xs.foldl MathAudit.sumStep .minusZero).finish =
      if xs.all (fun p => p.1 && p.2 == 0) then Number.negZero else (MathAudit.realSum xs).toNumber :=
  MathAudit.sum_finite xs

example : Math.constant .sqrt2 = .finite false 0x3ff6a09e667f3bcd := by decide +kernel


example : Math.constant .sqrt1_2 = .finite false 0x3fe6a09e667f3bcd := by decide +kernel
example : Math.sqrtValue (.finite false 1) = .finite false 0x1e60000000000000 := by decide +kernel
example : Math.sqrtValue (.finite false 0x7fefffffffffffff) = .finite false 0x5fefffffffffffff :=
  by decide +kernel

end Checks.Sqrt
