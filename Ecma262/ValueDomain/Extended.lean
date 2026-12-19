module

public import Ecma262.ValueDomain.Arithmetic

@[expose] public section

namespace Ecma262.ValueDomain.ExtendedReal
set_option exponentiation.threshold 2200

/-- Indeterminate forms are not assigned values. An Option result here
represents partiality of the mathematical operation itself. -/
noncomputable def neg : ExtendedReal → ExtendedReal
  | .finite x => .finite (-x)
  | .inf s => .inf (!s)

noncomputable def add : ExtendedReal → ExtendedReal → Option ExtendedReal
  | .finite x, .finite y => some (.finite (x+y))
  | .inf s, .inf t => if s = t then some (.inf s) else none
  | .inf s, .finite _ | .finite _, .inf s => some (.inf s)

noncomputable def sub (x y : ExtendedReal) := add x y.neg

/-- Only nonzero finite factors can multiply an infinity. -/
noncomputable def infiniteProduct (s : Bool) (x : Real) : Option ExtendedReal := by
  classical
  exact if x = 0 then none else some (.inf (s ^^ decide (x.halves < 0)))

noncomputable def mul : ExtendedReal → ExtendedReal → Option ExtendedReal
  | .finite x, .finite y => some (.finite (x*y))
  | .inf s, .inf t => some (.inf (s ^^ t))
  | .inf s, .finite x | .finite x, .inf s => infiniteProduct s x

open Classical in
noncomputable def divide : ExtendedReal → ExtendedReal → Option ExtendedReal
  | .inf _, .inf _ => none
  | .finite _, .inf _ => some (.finite 0)
  | .inf s, .finite y => infiniteProduct s y
  | .finite x, .finite y => if h : y = 0 then none else some (.finite (x.divide y h))

theorem neg_neg (x : ExtendedReal) : neg (neg x) = x := by cases x <;> simp [neg]

theorem add_undefined (x y : ExtendedReal) :
    x.add y = none ↔ ∃ s, x = .inf s ∧ y = .inf (!s) := by
  cases x <;> cases y <;> simp [add]
  rename_i s t; cases s <;> cases t <;> decide

theorem sub_undefined (x y : ExtendedReal) :
    x.sub y = none ↔ ∃ s, x = .inf s ∧ y = .inf s := by
  cases x <;> cases y <;> simp [sub,add_undefined,neg]

theorem mul_undefined (x y : ExtendedReal) :
    x.mul y = none ↔ (∃ s, x = .inf s ∧ y = .finite 0) ∨
      (∃ s, y = .inf s ∧ x = .finite 0) := by
  cases x <;> cases y <;> simp [mul,infiniteProduct]

theorem divide_undefined (x y : ExtendedReal) :
    x.divide y = none ↔ y = .finite 0 ∨ ∃ s t, x = .inf s ∧ y = .inf t := by
  cases x <;> cases y <;> simp [divide,infiniteProduct]

theorem sign (x : Real) : decide (x.halves < 0) = true ↔ x < 0 := by
  rw [decide_eq_true_eq]
  exact (Real.lt_boundary x 0).symm

theorem abs_not_negative (x : Real) : 0 ≤ x.abs := by
  rcases Real.trichotomy x 0 with h|rfl|h
  · rw [Real.abs_negative h]
    exact .inl (by simpa only [Real.neg_zero] using (Real.neg_lt 0 x).mpr h)
  · rw [Real.abs_nonnegative (Real.le_refl _)]
    exact Real.le_refl _
  rw [Real.abs_nonnegative (.inl h)]
  exact .inl h

end Ecma262.ValueDomain.ExtendedReal
