module

public import Ecma262.ValueDomain.Trig.Targets
public import Ecma262.Runtime.MathMethods

@[expose] public section

namespace Ecma262.ValueDomain.Trigonometry
open Real Ecma262.Runtime
open scoped Real.Algebra
noncomputable section

theorem piFraction_bound (s : Bool) {a d : Nat} (h : a ≤ d) (pd : 0 < d) :
    let z := piFraction (Number.signed s a) d pd
    (-pi ≤ z ∧ z ≤ pi) := by
  dsimp only [piFraction]
  rw [← mul_le_iff (Circle.cast_pos pd),← mul_le_iff (Circle.cast_pos pd) (divide ..) pi]
  change -pi * ofInt d ≤ divide _ (ofInt d) _ * ofInt d ∧
    divide _ (ofInt d) _ * ofInt d ≤ pi * ofInt d
  rw [divide_mul]
  have pos := mul_nonneg (Circle.cast_nn a) (.inl Circle.pi_pos)
  have le := mul_le_mul_nonneg (Circle.cast_le h) (.inl Circle.pi_pos)
  change 0 ≤ ofInt a * pi at pos
  change ofInt a * pi ≤ ofInt d * pi at le
  cases s <;> simp only [Number.signed,ite_true,Bool.false_eq_true,ite_false,ofInt_neg] <;>
    grind only

theorem atan2_range {y x r z}
    (run : Math.decideAtan2 y x = .external r) (target : Target r z) : -pi ≤ z ∧ z ≤ pi := by
  cases x with
  | nan => cases y <;> contradiction
  | inf b | finite b _ =>
    cases b <;> cases y <;>
      simp only [Math.decideAtan2,Math.negative,ite_true,ite_false,Bool.false_eq_true] at run
    all_goals
      repeat' split at run
      all_goals first
        | contradiction
        | cases Math.Decision.external.inj run
          cases target <;> first
          | apply piFraction_bound;decide
          | apply quadrant_bound;assumption

/-- The runtime invokes the policy with the original argument and
the very request whose exact mathematical target is given here.
The policy result need not equal the correctly rounded target. -/
theorem runtime_delegated (realm : Realm) (op : Math.Unary) (ok : supported op = true)
    (n : Number) (r : Math.Request) (run : Math.decideUnary op n = .external r) (extra : List Value) :
    (∃ z, Target r z) ∧
      mathMethod realm (.unary op) (.number n :: extra) =
        .done (.number (realm.mathPolicy.approximate (.unary op n) r run)) := by
  refine ⟨delegated ok run,?_⟩
  change Program.done (Value.number (realm.mathPolicy.resolve (.unary op n))) = _
  rw [MathPolicy.resolve_external _ (.unary op n) (req := r) run]

theorem runtime_atan2 (realm : Realm) (y x : Number) (r : Math.Request)
    (run : Math.decideAtan2 y x = .external r) (extra : List Value) :
    (∃ z, Target r z ∧ -pi ≤ z ∧ z ≤ pi) ∧
      mathMethod realm .atan2 (.number y :: .number x :: extra) =
        .done (.number (realm.mathPolicy.approximate (.atan2 y x) r run)) := by
  obtain ⟨z,t⟩ := atan2_delegated run
  refine ⟨⟨z,t,atan2_range run t⟩,?_⟩
  change Program.done (Value.number (realm.mathPolicy.resolve (.atan2 y x))) = _
  rw [MathPolicy.resolve_external _ (.atan2 y x) (req := r) run]

open Circle
open Number (ticks)

theorem signed_finite (s : Bool) (m : Magnitude) :
    finite s m = if s then -finite false m else finite false m := by
  cases s
  · rfl
  change finite true m = -finite false m
  apply cancel (ofInt_nonzero (a := Number.scale) (by decide +kernel))
  rw [finite,finite,neg_mul,ticks_scale,ticks_scale,← ofInt_neg]
  rfl

/-- For non-axis finite inputs the exact target is the bearing of the
actual vector. Both coordinates are recovered with the same strictly
positive radius, for all four sign combinations. -/
theorem atan2_bearing (a b : Bool) {m n : Magnitude} (hm : m ≠ 0) (hn : n ≠ 0)
    {z : Real} (h : Target (.atanQuadrant a b (ticks m) (ticks n)) z) :
    ∃ r : Real, 0 < r ∧ cos z*r = finite b n ∧ sin z*r = finite a m := by
  have py := Number.ticks_positive _ hm
  have px := Number.ticks_positive _ hn
  let u := ratio (ticks m) (ticks n) px
  have slope : u * finite false n = finite false m := by
    unfold u
    rw [ratio_abs false false hm hn,
      abs_nonnegative (.inl (positive_ratio (Ecma262.ValueDomain.finite_pos hm) (Ecma262.ValueDomain.finite_pos hn))),
      divide_mul]
  have hc := Trig.cos_pos (atan_range u)
  let r := divide (finite false n) (cos (atan u)) (ne_of_pos hc)
  have er : cos (atan u) * r = finite false n := by rw [mul_comm];exact divide_mul ..
  have yr : sin (atan u) * r = finite false m := by
    rw [← tan_mul_cos _ (ne_of_pos hc),tan_atan,mul_assoc,er,slope]
  have θ : z = quadrant a b (atan u) := h.unique (.atan2 _ _ _ _ py px)
  have low := atan_nonnegative (.inl (ratio_positive py px))
  have high := (atan_range u).2
  let p := pointAt (atan u) low (.inl high)
  have eq : angle p = atan u := angle_pointAt ..
  refine ⟨r,positive_ratio (Ecma262.ValueDomain.finite_pos hn) hc,?_⟩
  rw [θ,← eq,signed_finite b,signed_finite a]
  rw [← eq,cos,direct_angle] at er
  rw [← eq,sin,direct_angle] at yr
  change p.x*r = _ at er
  change p.y*r = _ at yr
  have neg : -pi + angle p = -(pi-angle p) := by grind only
  cases a <;> cases b <;>
    simp only [quadrant,Bool.false_eq_true,ite_true,ite_false,neg,cos,sin,
      direct_angle,direct_reflect,direct_neg,direct_both,flipX,flipY,plane,neg_mul,er,yr,and_self]

end
end Ecma262.ValueDomain.Trigonometry
