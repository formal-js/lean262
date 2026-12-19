module

public import Ecma262.ValueDomain.Power.Runtime

@[expose] public section

namespace Ecma262.ValueDomain.Real
open scoped Algebra

/-- Positive root via the real power, with the rational exponent 1/3. -/
noncomputable def cubeRootPos (x : Real) (p : 0 < x) :=
  positivePower x (divide 1 (ofInt 3) (ofInt_nonzero (by decide))) p

theorem cubeRootPos_pos (x : Real) (p : 0 < x) : 0 < cubeRootPos x p :=
  positivePower_pos ..

theorem cubeRootPos_cube (x : Real) (p : 0 < x) : (cubeRootPos x p)^3 = x := by
  have eq := (positivePower_rational p (cubeRootPos_pos x p) 1 3 (by decide)).mp rfl
  change (cubeRootPos x p)^3 = 1*x at eq
  rwa [one_mul] at eq

open Classical in
noncomputable def cbrt (x : Real) : Real :=
  if p : 0 < x then cubeRootPos x p
  else if n : x < 0 then -cubeRootPos (-x) (by
    simpa only [neg_zero] using (neg_lt 0 x).mpr n) else 0

theorem cbrt_cube (x : Real) : (cbrt x)^3 = x := by
  unfold cbrt
  split
  · exact cubeRootPos_cube ..
  next p =>
    split
    next h =>
      have neg (t : Real) : ((-t)^3 : Real) = -(t^3 : Real) := by grind only
      rw [neg,cubeRootPos_cube,neg_neg]
    next h =>
      rcases trichotomy 0 x with a|e|b
      · contradiction
      · rw [← e];grind only
      contradiction

theorem cube_strict {x y : Real} (lt : x < y) : x^3 < y^3 := by
  have factor : y^3-x^3 = (y-x) * ((y-x)*(y-x) + (y+x)*(y+x) + (y+x)*(y+x) + (y+x)*(y+x)) *
      divide 1 (ofInt 4) (ofInt_nonzero (by decide : (4:Int) ≠ 0)) := by
    apply cancel (ofInt_nonzero (by decide : (4:Int) ≠ 0))
    rw [mul_assoc _ (divide ..),divide_mul]
    change (y^3-x^3) * 4 = _
    grind only
  have sq (z : Real) : 0 ≤ z*z := by
    rcases trichotomy 0 z with l|e|g
    · exact .inl (mul_pos l l)
    · rw [← e,zero_mul]; exact le_refl _
    have p : 0 < -z := by simpa only [neg_zero] using (neg_lt 0 z).mpr g
    simpa only [neg_mul,mul_neg,neg_neg] using (show (0:Real) ≤ -z * -z from .inl (mul_pos p p))
  have add {a b : Real} (p : 0 < a) (q : 0 ≤ b) : 0 < a+b :=
    lt_of_lt_of_le p (by simpa only [add_zero] using add_le_add (le_refl a) q)
  have h : 0 < y-x := by rw [lt_sub_iff,zero_add]; exact lt
  have f := add (add (add (mul_pos h h) (sq (y+x))) (sq (y+x))) (sq (y+x))
  have r : 0 < y^3-x^3 := by
    rw [factor]
    exact mul_pos (mul_pos h f) (positive_ratio zero_lt_one ((ofInt_lt 0 4).mpr (by decide)))
  rwa [lt_sub_iff,zero_add] at r

theorem cbrt_unique {x y : Real} (e : y^3 = x) : cbrt x = y := by
  rcases trichotomy (cbrt x) y with l|eq|g
  · have h := cube_strict l
    rw [cbrt_cube,e] at h
    exact False.elim (lt_irrefl _ h)
  · exact eq
  have h := cube_strict g
  rw [cbrt_cube,e] at h
  exact False.elim (lt_irrefl _ h)

end Ecma262.ValueDomain.Real

namespace Ecma262.ValueDomain.Power
open Number (ticks scale)
open scoped Real.Algebra
set_option exponentiation.threshold 2200

abbrev Term := Bool × Magnitude

def asNumber (p : Term) := Number.finite p.1 p.2

def squaredTicks (p : Term) := (ticks p.2)^2

noncomputable def sumSquares : List Term → Real
  | [] => 0
  | (s,m) :: xs => finite s m * finite s m + sumSquares xs

theorem sumSquares_exact (xs : List Term) :
    sumSquares xs * Real.ofInt ((scale * scale : Nat) : Int) =
      Real.ofInt (↑((xs.map squaredTicks).sum) : Int) := by
  induction xs with
  | nil =>
    rw [sumSquares, Real.zero_mul]; rfl
  | cons x xs ih =>
    obtain ⟨s,m⟩ := x
    rw [sumSquares,Real.add_mul,ih,finite,Real.ticks_product,List.map_cons,List.sum_cons,
      Int.natCast_add,Real.ofInt_add]
    have e : Number.numerator s m * Number.numerator s m = (squaredTicks (s,m) : Int) := by
      cases s <;> simp [Number.numerator,Number.signed,squaredTicks,Nat.pow_two,Int.neg_mul,Int.mul_neg]
    rw [e]

theorem sumSquares_nonnegative (xs : List Term) : 0 ≤ sumSquares xs := by
  have p := LogConstants.nat_pos (show 0 < scale * scale from Nat.mul_pos
    (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  rw [← Real.mul_le_iff p,Real.zero_mul,sumSquares_exact]
  exact (Real.ofInt_le 0 _).mpr (Int.natCast_nonneg _)

/-- The ideal value for the implementation-approximated finite hypot
request. The sum is taken before rounding and the root is mathematical. -/
noncomputable def hypot (xs : List Term) := Real.sqrt (sumSquares xs) (sumSquares_nonnegative xs)

theorem hypot_exact (xs : List Term) :
    0 ≤ hypot xs ∧ hypot xs * hypot xs * Real.ofInt ((scale*scale : Nat):Int) =
      Real.ofInt (↑((xs.map squaredTicks).sum):Int) := by
  refine ⟨Real.sqrt_nonneg ..,?_⟩
  rw [hypot,Real.sqrt_sq,sumSquares_exact]

theorem hypot_request (xs : List Term) :
    Math.decideHypot (xs.map asNumber) =
      if xs.all (fun p => p.2 == 0) then .exact .zero
      else .external (.hypot (xs.map squaredTicks).sum) := by
  have fold (a : Nat) : (xs.map asNumber).foldl (fun t n => match n with
      | .finite _ m => t + ticks m ^ 2
      | _ => t) a = a + (xs.map squaredTicks).sum := by
    induction xs generalizing a with
    | nil => simp
    | cons p ps ih =>
      rw [List.map_cons,List.foldl_cons,ih,List.map_cons,List.sum_cons,← Nat.add_assoc];rfl
  simp [Math.decideHypot,List.all_map,Function.comp_def,asNumber,Number.isNaN,
    Number.isFinite,Number.isZero]
  split
  · rfl
  exact congrArg (fun n => Math.Decision.external (.hypot n)) ((fold 0).trans (Nat.zero_add _))

end Ecma262.ValueDomain.Power
