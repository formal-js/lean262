module

public import Ecma262.ValueDomain.Power.Roots

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.ValueDomain.Real
open scoped Algebra

theorem exp_lt (x y : Real) : exp x < exp y ↔ x < y := by
  rw [← ln_lt (exp_positive _) (exp_positive _),ln_exp,ln_exp]

theorem exp_injective {x y : Real} (h : exp x = exp y) : x = y := by
  rcases trichotomy x y with l|e|g
  · exact False.elim ((lt_iff_not_le ..).mp ((exp_lt ..).mpr l) (.inr h.symm))
  · exact e
  exact False.elim ((lt_iff_not_le ..).mp ((exp_lt ..).mpr g) (.inr h))

theorem exp_neg_inverse (x : Real) : exp x * exp (-x) = 1 := by
  rw [← exp_add,add_neg,exp_zero]

theorem pos_sum {x y : Real} (p : 0 < x) (q : 0 < y) : 0 < x+y := by
  apply lt_of_lt_of_le p
  simpa only [add_zero] using add_le_add (le_refl x) (.inl q)

theorem exp_sum_positive (x : Real) : 0 < exp x + exp (-x) :=
  pos_sum (exp_positive _) (exp_positive _)

/-- Ideal functions used in the hyperbolic clauses. All operations
below are on mathematical values, with no intermediate Number rounding. -/
noncomputable def sinh (x : Real) := divide (exp x - exp (-x)) (ofInt 2) (ne_of_pos LogConstants.two)
noncomputable def cosh (x : Real) := divide (exp x + exp (-x)) (ofInt 2) (ne_of_pos LogConstants.two)
noncomputable def tanh (x : Real) := divide (exp x - exp (-x)) (exp x + exp (-x))
  (ne_of_pos (exp_sum_positive x))

theorem sinh_eq (x : Real) : sinh x * 2 = exp x - exp (-x) := divide_mul ..
theorem cosh_eq (x : Real) : cosh x * 2 = exp x + exp (-x) := divide_mul ..
theorem tanh_eq (x : Real) : tanh x * (exp x + exp (-x)) = exp x - exp (-x) := divide_mul ..

theorem cosh_positive (x : Real) : 0 < cosh x :=
  positive_ratio (exp_sum_positive x) LogConstants.two

theorem cosh_sq_sub_sinh_sq (x : Real) : cosh x * cosh x - sinh x * sinh x = 1 := by
  have a := cosh_eq x
  have b := sinh_eq x
  have c := exp_neg_inverse x
  have d : (cosh x * 2) * (cosh x * 2) - (sinh x * 2) * (sinh x * 2) = 4 := by
    rw [a,b]
    calc _ = (exp x * exp (-x)) * 4 := by grind only
         _ = _ := by rw [c,one_mul]
  have h : 0 < (4:Real) := (ofInt_lt 0 4).mpr (by decide)
  apply cancel (ne_of_pos h)
  rw [one_mul]
  exact Eq.trans (show (cosh x * cosh x - sinh x * sinh x)*4 = (cosh x * 2) * (cosh x * 2) - (sinh x * 2) * (sinh x * 2) by grind only) d

theorem sinh_strict {x y : Real} (lt : x < y) : sinh x < sinh y := by
  have a := (exp_lt x y).mpr lt
  have b := (exp_lt (-y) (-x)).mpr ((neg_lt ..).mpr lt)
  have p : 0 < (2:Real) := LogConstants.two
  rw [← mul_lt_iff p,sinh_eq,sinh_eq,sub_eq_add_neg,sub_eq_add_neg]
  apply lt_of_lt_of_le ((add_lt_add_iff ..).mpr a)
  rw [add_le_add_left,neg_le]
  exact .inl b

theorem sinh_injective {x y : Real} (e : sinh x = sinh y) : x = y := by
  rcases trichotomy x y with l|eq|g
  · exact False.elim ((lt_iff_not_le ..).mp (sinh_strict l) (.inr e.symm))
  · exact eq
  exact False.elim ((lt_iff_not_le ..).mp (sinh_strict g) (.inr e))

theorem sinh_nonnegative {x : Real} (p : 0 ≤ x) : 0 ≤ sinh x := by
  have zero : sinh 0 = 0 := by
    apply cancel (ne_of_pos (show (0:Real) < 2 from LogConstants.two))
    rw [sinh_eq,neg_zero,sub_self,zero_mul]
  rcases p with l|rfl
  · exact .inl (zero ▸ sinh_strict l)
  exact .inr zero.symm

theorem cosh_injective {x y : Real} (px : 0 ≤ x) (py : 0 ≤ y) (e : cosh x = cosh y) :
    x = y := by
  have a := cosh_sq_sub_sinh_sq x
  have b := cosh_sq_sub_sinh_sq y
  apply sinh_injective
  apply (sq_eq_sq_iff (sinh_nonnegative px) (sinh_nonnegative py)).mp
  grind only

theorem tanh_injective {x y : Real} (e : tanh x = tanh y) : x = y := by
  have a := tanh_eq x
  have b := tanh_eq y
  have c : exp x * exp (-y) = exp y * exp (-x) := by
    have p := congrArg (· * (exp y + exp (-y))) a
    have q := congrArg (· * (exp x + exp (-x))) b
    rw [e] at p
    apply cancel (ne_of_pos (show (0:Real) < 2 from LogConstants.two))
    grind only
  rw [← exp_add,← exp_add] at c
  have h := exp_injective c
  grind only

private theorem increment (x : Real) : x < x+1 := by
  rw [add_comm]
  simpa only [zero_add] using (add_lt_add_iff 0 1 x).mpr zero_lt_one

theorem plus_square (x : Real) : 0 ≤ x*x+1 :=
  .inl (lt_of_le_of_lt (Ecma262.ValueDomain.Real.mul_self_nonneg _) (increment _))

theorem asinh_pos (x : Real) : 0 < x + sqrt (x*x+1) (plus_square x) := by
  have p := sqrt_nonneg (x*x+1) (plus_square x)
  have q : -x < sqrt (x*x+1) (plus_square x) := by
    rcases trichotomy 0 (-x) with l|e|g
    · rw [← sq_lt_sq_iff (.inl l) p,neg_mul,mul_neg,neg_neg,sqrt_sq]
      exact increment _
    · rw [← e] -- handled using the strictly positive radicand
      apply (sq_lt_sq_iff (le_refl _) p).mp
      rw [sqrt_sq,zero_mul]
      exact lt_of_le_of_lt (Ecma262.ValueDomain.Real.mul_self_nonneg _) (increment _)
    exact lt_of_lt_of_le g p
  have r := (add_lt_add_iff _ _ x).mpr q
  rwa [neg_add,add_comm] at r

noncomputable def asinh (x : Real) := ln _ (asinh_pos x)

private theorem exp_neg_log {z w : Real} (p : 0 < z) (h : w*z = 1) :
    exp (-(ln z p)) = w := by
  apply cancel (ne_of_pos p)
  have inv := exp_neg_inverse (ln z p)
  rw [exp_ln,mul_comm] at inv
  exact inv.trans h.symm

theorem sinh_asinh (x : Real) : sinh (asinh x) = x := by
  let w := sqrt (x*x+1) (plus_square x)
  have r : w*w = x*x+1 := sqrt_sq ..
  have inv : (w-x)*(x+w) = 1 := by grind only
  have h := exp_neg_log (asinh_pos x) inv
  apply cancel (ne_of_pos (show (0:Real) < 2 from LogConstants.two))
  rw [sinh_eq,asinh,h,exp_ln]
  change x+w-(w-x) = _
  grind only

theorem asinh_sinh (x : Real) : asinh (sinh x) = x := sinh_injective (sinh_asinh _)

theorem minus_square {x : Real} (p : 1 ≤ x) : 0 ≤ x*x-1 := by
  rw [le_sub_iff,zero_add]
  have q := lt_of_lt_of_le zero_lt_one p
  have h := mul_le_mul_nonneg p (.inl q)
  rw [one_mul] at h
  exact le_trans p h

theorem acosh_arg {x : Real} (p : 1 ≤ x) :
    1 ≤ x + sqrt (x*x-1) (minus_square p) := by
  simpa only [add_zero] using add_le_add p (sqrt_nonneg (x*x-1) (minus_square p))

noncomputable def acosh (x : Real) (p : 1 ≤ x) :=
  ln _ (lt_of_lt_of_le zero_lt_one (acosh_arg p))

theorem acosh_nonnegative {x : Real} (p : 1 ≤ x) : 0 ≤ acosh x p := by
  let a := x + sqrt (x*x-1) (minus_square p)
  have pa : 0 < a := lt_of_lt_of_le zero_lt_one (acosh_arg p)
  rcases acosh_arg p with lt|eq
  · exact .inl (ln_positive pa lt)
  exact .inr ((ln_zero_iff pa).mpr eq.symm).symm

theorem cosh_acosh (x : Real) (p : 1 ≤ x) : cosh (acosh x p) = x := by
  let w := sqrt (x*x-1) (minus_square p)
  have r : w*w = x*x-1 := sqrt_sq ..
  have inv : (x-w)*(x+w) = 1 := by grind only
  have h := exp_neg_log (lt_of_lt_of_le zero_lt_one (acosh_arg p)) inv
  apply cancel (ne_of_pos (show (0:Real) < 2 from LogConstants.two))
  rw [cosh_eq,acosh,h,exp_ln]
  change x+w+(x-w) = _
  grind only

theorem acosh_unique {x y : Real} (p : 1 ≤ x) (q : 0 ≤ y) (h : cosh y = x) :
    acosh x p = y :=
  cosh_injective (acosh_nonnegative p) q ((cosh_acosh _ _).trans h.symm)


theorem one_plus_positive {x : Real} (l : -1 < x) : 0 < 1+x := by
  have h := (add_lt_add_iff _ _ 1).mpr l
  rwa [neg_add,add_comm] at h

theorem one_minus_positive {x : Real} (u : x < 1) : 0 < 1-x := by
  rw [lt_sub_iff,zero_add]; exact u

noncomputable def atanh (x : Real) (l : -1 < x) (u : x < 1) :=
  divide (ln _ (positive_ratio (one_plus_positive l) (one_minus_positive u)))
    (ofInt 2) (ne_of_pos LogConstants.two)

theorem tanh_atanh (x : Real) (l : -1 < x) (u : x < 1) : tanh (atanh x l u) = x := by
  let t := atanh x l u
  let v := divide (1+x) (1-x) (ne_of_pos (one_minus_positive u))
  have vp : 0 < v := positive_ratio (one_plus_positive l) (one_minus_positive u)
  have eq : t * 2 = ln v vp := divide_mul ..
  have step : exp t * exp t = v := by
    rw [← exp_add,show t+t = t*2 by grind only,eq,exp_ln]
  have ratio : exp t * exp t * (1-x) = 1+x := by rw [step];exact divide_mul ..
  have inv := exp_neg_inverse t
  have e : exp t = (1+x)*exp (-t) + x*exp t := by
    have z := congrArg (· * exp (-t)) ratio
    rw [mul_assoc (exp t) (exp t), mul_assoc (exp t) (exp t * _),
      mul_assoc (exp t) (1-x), mul_comm (1-x),← mul_assoc (exp t) (exp (-t)),inv] at z
    grind only
  change tanh t = _
  apply cancel (ne_of_pos (exp_sum_positive t))
  rw [tanh_eq]
  grind only

theorem atanh_unique {x y : Real} (l : -1 < x) (u : x < 1) (h : tanh y = x) :
    atanh x l u = y := tanh_injective ((tanh_atanh x l u).trans h.symm)

end Ecma262.ValueDomain.Real
