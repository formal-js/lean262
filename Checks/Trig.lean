import Ecma262.ValueDomain.Trig.Combined

namespace Checks.Trig
open Ecma262 Ecma262.ValueDomain Ecma262.ValueDomain.Real
open Ecma262.ValueDomain.Real.Circle Ecma262.ValueDomain.Trigonometry
open scoped Real.Algebra

example (x : Real) : cos x*cos x + sin x*sin x = 1 := cos_sq_sin_sq x

example : cos pi = -1 ∧ sin pi = 0 := by
  have h := direct_reflect east
  simp only [angle_east,sub_eq_add_neg,neg_zero,add_zero] at h
  rw [cos,sin,h];exact ⟨rfl,rfl⟩

example : cos quarterLength = 0 ∧ sin quarterLength = 1 := by
  rw [← angle_north,cos,sin,direct_angle]
  exact ⟨rfl,rfl⟩

example : asin (-1) (by unfold Real.Trig.Unit;grind only) = -quarterLength := by
  apply Real.Trig.sin_injective (asin_range ..)
  · unfold Real.Trig.Quadrants; have := quarter_pos; grind only
  rw [sin_asin,← angle_north,sin,direct_neg];rfl

example : acos (-1) (by unfold Real.Trig.Unit;grind only) = pi := by
  apply Real.Trig.cos_injective (acos_range ..) ⟨.inl pi_pos,le_refl _⟩
  have h := direct_reflect east
  simp only [angle_east,sub_eq_add_neg,neg_zero,add_zero] at h
  rw [cos_acos,cos,h];rfl

example (x : Real) : tan (atan x) (ne_of_pos (Real.Trig.cos_pos (atan_range x))) = x :=
  tan_atan x

example (s : Bool) (m : Magnitude) : cos (finite s m) ≠ 0 :=
  Real.Trig.Separation.finite_nonpole s m

example : Target (.function .tan (.finite false 0x7fefffffffffffff))
    (tan (finite false 0x7fefffffffffffff) (Real.Trig.Separation.finite_nonpole _ _)) :=
  .function (finite_value ..) (.tan _ _)

example : Math.decideAtan2 .negZero .negZero = .external (.multipleOfPi (-1) 1) ∧
    Target (.multipleOfPi (-1) 1) (-pi) := by
  have eq : piFraction (-1) 1 (by decide) = -pi := by
    apply divide_unique
    rw [ofInt_neg]
    change -pi * 1 = -1*pi
    grind only
  rw [← eq]
  exact ⟨rfl,.multiple _ _ (by decide)⟩

example : Math.decideAtan2 (.inf true) (.inf true) = .external (.multipleOfPi (-3) 4) ∧
    Target (.multipleOfPi (-3) 4) (piFraction (-3) 4 (by decide)) :=
  ⟨rfl,.multiple _ _ (by decide)⟩

example (s t : Bool) {m n : Magnitude} (hm : m ≠ 0) (hn : n ≠ 0) :
    ∃ z r : Real, Target (.atanQuadrant s t (Number.ticks m) (Number.ticks n)) z ∧
      0 < r ∧ cos z*r = finite t n ∧ sin z*r = finite s m := by
  have h := (atan2_ordinary s t hm hn).2.1
  obtain ⟨r,b⟩ := atan2_bearing s t hm hn h
  exact ⟨_,r,h,b⟩

example {args : Runtime.MathInput} {r : Math.Request} (run : args.decision = .external r) :
    ∃ z, Approximation.Target r z ∧ ∀ w, Approximation.Target r w → w = z := by
  obtain ⟨z,t⟩ := Approximation.delegated run
  exact ⟨z,t,fun _ g => g.unique t⟩

example (xs : List Power.Term) : Approximation.Target
    (.hypot (xs.map Power.squaredTicks).sum) (Power.hypot xs) := Power.hypot_exact xs

example (x : Number) (z : Real) (h : Functions.Target .exp x z) :
    Approximation.Target (.function .exp x) z := h

example (x y : Number) (z : Real) (h : Power.Ideal x y z) :
    Approximation.Target (.power x y) z := h

end Checks.Trig
