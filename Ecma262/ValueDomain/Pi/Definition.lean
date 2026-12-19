module

public import Ecma262.ValueDomain.Pi.Circle

@[expose] public section

namespace Ecma262.ValueDomain.Real
open scoped Algebra
namespace Circle

theorem acute_bound {p q : Point} (h : 0 < dot p q) :
    ∃ u, ∀ s, Polygon p q s → s ≤ u := by
  refine ⟨divide (det p q) (dot p q) (ne_of_pos h),?_⟩
  intro s g
  rw [← mul_le_iff h,divide_mul]
  exact g.bounds.2.2

/-- The unit quadrant is rectifiable. Its two halves have positive
endpoint dot products, so the tangent estimate applies separately. -/
theorem quadrant_length :
    ∃ v, (∀ s, Polygon east north s → s ≤ v) ∧
      (∀ u, (∀ s, Polygon east north s → s ≤ u) → v ≤ u) := by
  apply complete _ ⟨_,Polygon.single quarter⟩
  obtain ⟨m,l,r,e,h⟩ := bisect quarter
  have pos : 0 < dot east m := by
    have n := dot_nn east m
    have z := dot_nn east north
    rcases n with p|p
    · exact p
    rw [← p,zero_mul,mul_zero] at h
    grind only
  obtain ⟨a,u⟩ := acute_bound pos
  obtain ⟨b,v⟩ := acute_bound (show 0 < dot m north by rwa [← e])
  refine ⟨a+b,?_⟩
  intro s h
  obtain ⟨x,y,p,q,le⟩ := h.split l r
  exact le_trans le (add_le_add (u _ p) (v _ q))

noncomputable def quarterLength := quadrant_length.choose

theorem quarter_upper {s} (h : Polygon east north s) : s ≤ quarterLength :=
  quadrant_length.choose_spec.1 _ h

theorem quarter_least {u} (h : ∀ s, Polygon east north s → s ≤ u) : quarterLength ≤ u :=
  quadrant_length.choose_spec.2 _ h

end Circle

/-- Twice the length of the first quadrant of the unit circle.
The circumference-to-diameter characterization is proved for every
center and positive radius in the Euclidean plane. -/
noncomputable def pi : Real := 2*Circle.quarterLength

end Ecma262.ValueDomain.Real
