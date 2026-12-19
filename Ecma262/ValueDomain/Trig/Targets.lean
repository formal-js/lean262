module

public import Ecma262.ValueDomain.Trig.Inverse
public import Ecma262.ValueDomain.Trig.Separation

@[expose] public section

namespace Ecma262.ValueDomain.Trigonometry
open Real
open Math (Unary Request)
open scoped Real.Algebra
noncomputable section
set_option exponentiation.threshold 2200

def supported : Unary → Bool
  | .acos | .asin | .atan | .cos | .sin | .tan => true
  | _ => false

/-- Exact real targets before implementation approximation. -/
inductive Ideal : Unary → Real → Real → Prop where
  | acos (x : Real) (h : Trig.Unit x) : Ideal .acos x (x.acos h)
  | asin (x : Real) (h : Trig.Unit x) : Ideal .asin x (x.asin h)
  | atan (x : Real) : Ideal .atan x x.atan
  | cos (x : Real) : Ideal .cos x x.cos
  | sin (x : Real) : Ideal .sin x x.sin
  | tan (x : Real) (h : x.cos ≠ 0) : Ideal .tan x (x.tan h)

theorem Ideal.unique {op x y z} (a : Ideal op x y) (b : Ideal op x z) : y = z := by
  cases a <;> cases b <;> rfl

def quadrant (yNeg xNeg : Bool) (a : Real) : Real :=
  if xNeg then if yNeg then -pi+a else pi-a
  else if yNeg then -a else a

def ratio (y x : Nat) (px : 0 < x) : Real :=
  divide (ofInt y) (ofInt x) (ne_of_pos (Circle.cast_pos px))

def piFraction (n : Int) (d : Nat) (pd : 0 < d) : Real :=
  divide (ofInt n * pi) (ofInt d) (ne_of_pos (Circle.cast_pos pd))

inductive Target : Request → Real → Prop where
  | function {op n x z} (input : mathematical (.number n) = some x) (ideal : Ideal op x z) :
      Target (.function op n) z
  | multiple (n d) (pd : 0 < d) :
      Target (.multipleOfPi n d) (piFraction n d pd)
  | atan2 (a b y x) (py : 0 < y) (px : 0 < x) :
      Target (.atanQuadrant a b y x) (quadrant a b (atan (ratio y x px)))

theorem Target.unique {r z w} (a : Target r z) (b : Target r w) : z = w := by
  cases a with
  | function h g =>
    cases b with
    | function k l =>
      cases Option.some.inj (h.symm.trans k)
      exact g.unique l
  | multiple | atan2 => cases b; rfl

theorem in_unit {s : Bool} {m : Magnitude}
    (ok : Number.one.lessThan (Math.absValue (.finite s m)) ≠ some true) :
    Trig.Unit (finite s m) := by
  have small : Number.ticks m ≤ Number.scale := by
    apply Nat.le_of_not_gt
    intro large
    apply ok
    change some (decide ((Number.ticks 0x3ff0000000000000:Int) < Number.ticks m)) = some true
    rw [show Number.ticks 0x3ff0000000000000 = Number.scale by decide]
    simp [large]
  have minus : -(1:Real) = Real.ofInt (-1) := (Real.ofInt_neg 1).symm
  unfold Trig.Unit
  rw [minus,show (1:Real) = Real.ofInt 1 from rfl]
  simp only [finite,Number.numerator,Real.ofInt,Real.ofTicks,Real.boundary_le,Int.neg_mul,
    Int.one_mul]
  simp only [boundary]
  cases s <;> simp only [Number.signed,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem finite_request {op : Unary} (ok : supported op = true) {s : Bool} {m : Magnitude} {r}
    (run : Math.decideUnary op (.finite s m) = .external r) :
    r = .function op (.finite s m) := by
  cases op <;> first | contradiction | simp [Math.decideUnary,Number.isNaN,Number.isFinite] at run
  all_goals
    repeat' split at run
    all_goals first | contradiction | exact (Math.Decision.external.inj run).symm | exact run.symm

theorem finite_target {op : Unary} (ok : supported op = true) {s : Bool} {m : Magnitude} {r}
    (run : Math.decideUnary op (.finite s m) = .external r) : ∃ z, Target r z := by
  obtain rfl := finite_request ok run
  suffices ∃ z, Ideal op (finite s m) z by
    obtain ⟨z,h⟩ := this; exact ⟨z,.function (finite_value ..) h⟩
  cases op with
  | acos =>
    refine ⟨_,.acos _ (in_unit ?_)⟩
    intro h
    simp [Math.decideUnary,Number.isNaN,h] at run
  | asin =>
    refine ⟨_,.asin _ (in_unit ?_)⟩
    intro h
    simp [Math.decideUnary,Number.isNaN,h] at run
    split at run <;> contradiction
  | atan => exact ⟨_,.atan _⟩
  | sin => exact ⟨_,.sin _⟩
  | cos => exact ⟨_,.cos _⟩
  | tan => exact ⟨_,.tan _ (Trig.Separation.finite_nonpole s m)⟩
  | _ => contradiction

/-- All delegated trigonometric calls have a unique real target.
The two infinite inputs of atan generate a signed π/2 request. -/
theorem delegated {op : Unary} (ok : supported op = true) {n : Number} {r : Math.Request}
    (run : Math.decideUnary op n = .external r) : ∃ z, Target r z := by
  cases n with
  | finite s m => exact finite_target ok run
  | nan => rw [Math.nan_propagates] at run; contradiction
  | inf s =>
    cases op with
    | atan =>
      have h : .multipleOfPi (Number.signed s 1) 2 = r := Math.Decision.external.inj run
      subst r
      exact ⟨_,.multiple _ _ (by decide)⟩
    | _ => first | contradiction | cases s <;> revert run <;> decide

theorem atan2_delegated {y x : Number} {r : Request}
    (run : Math.decideAtan2 y x = .external r) : ∃ z, Target r z := by
  cases x with
  | nan => cases y <;> contradiction
  | inf b | finite b _ =>
    cases b <;> cases y <;> simp only [Math.decideAtan2,Math.negative,ite_true,ite_false,Bool.false_eq_true] at run
    all_goals
      repeat' split at run
      all_goals first
        | contradiction
        | cases Math.Decision.external.inj run
          first
            | exact ⟨_,.multiple _ _ (by decide)⟩
            | exact ⟨_,.atan2 _ _ _ _ (Number.ticks_positive _ (by assumption))
                (Number.ticks_positive _ (by assumption))⟩

theorem ratio_positive {y x : Nat} (py : 0 < y) (px : 0 < x) : 0 < ratio y x px :=
  positive_ratio (Circle.cast_pos py) (Circle.cast_pos px)

theorem quadrant_bound (a b : Bool) {y x : Nat} (py : 0 < y) (px : 0 < x) :
    let z := quadrant a b (atan (ratio y x px))
    (-pi ≤ z ∧ z ≤ pi) := by
  have low := atan_nonnegative (.inl (ratio_positive py px))
  have high := (atan_range (ratio y x px)).2
  have := Circle.pi_eq
  cases a <;> cases b <;> simp only [quadrant,ite_true,Bool.false_eq_true,ite_false] <;>
    grind only

open Number (ticks)

theorem ratio_abs (a b : Bool) {m n : Magnitude} (hm : m ≠ 0) (hn : n ≠ 0) :
    ratio (ticks m) (ticks n) (Number.ticks_positive _ hn) =
    (divide (finite a m) (finite b n) (finite_ne _ _ hn)).abs := by
  let t := ratio (ticks m) (ticks n) (Number.ticks_positive _ hn)
  have p : 0 < t := ratio_positive (Number.ticks_positive _ hm) _
  have e : t*ofInt (ticks n) = ofInt (ticks m) := divide_mul ..
  let z := divide (finite a m) (finite b n) (finite_ne _ _ hn)
  have eq : z * ofInt (Number.numerator b n) = ofInt (Number.numerator a m) :=
    ticks_quotient _ _ (numerator_ne _ _ hn)
  change t = z.abs
  have same : z = if a = b then t else -t := by
    apply cancel (ofInt_nonzero (numerator_ne b n hn))
    rw [eq]
    cases a <;> cases b <;> simp [Number.numerator,Number.signed,ofInt_neg,mul_neg,neg_mul,e]
  rw [same]
  split
  · rw [abs_nonnegative (.inl p)]
  rw [abs_negative (by grind only),neg_neg]

/-- The finite, non-axis atan2 branch uses the quotient of the exact
real values of the inputs. It never rounds a division to binary64. -/
theorem atan2_ordinary (a b : Bool) {m n : Magnitude} (hm : m ≠ 0) (hn : n ≠ 0) :
    let r := Request.atanQuadrant a b (ticks m) (ticks n)
    let t := (divide (finite a m) (finite b n) (finite_ne _ _ hn)).abs.atan
    Math.decideAtan2 (.finite a m) (.finite b n) = .external r ∧
    Target r (quadrant a b t) ∧ -pi ≤ quadrant a b t ∧ quadrant a b t ≤ pi := by
  dsimp only
  rw [← ratio_abs a b hm hn]
  refine ⟨by simp [Math.decideAtan2,hm,hn],
    .atan2 _ _ _ _ (Number.ticks_positive _ hm) (Number.ticks_positive _ hn),?_⟩
  exact quadrant_bound a b (Number.ticks_positive _ hm) (Number.ticks_positive _ hn)

theorem atan_infinite (s : Bool) :
    let r := Request.multipleOfPi (Number.signed s 1) 2
    Math.decideUnary .atan (.inf s) = .external r ∧
    Target r (if s then -Circle.quarterLength else Circle.quarterLength) := by
  refine ⟨rfl,?_⟩
  have e : piFraction (Number.signed s 1) 2 (by decide) =
      if s then -Circle.quarterLength else Circle.quarterLength := by
    apply divide_unique
    cases s <;> simp only [Number.signed,ite_true,ite_false,Bool.false_eq_true,ofInt_neg]
    · change _ * (2:Real) = 1*pi
      rw [Circle.pi_eq]; grind only
    change _ * (2:Real) = -1*pi
    rw [Circle.pi_eq];grind only
  rw [← e]
  exact .multiple _ _ (by decide)

end
end Ecma262.ValueDomain.Trigonometry
