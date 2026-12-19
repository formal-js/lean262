module

public import Ecma262.ValueDomain.Trig.Direction

@[expose] public section

namespace Ecma262.ValueDomain.Real
open scoped Algebra
open Circle
noncomputable section

namespace Trig

theorem from_x {p q : Point} (h : p.x = q.x) : p = q := by
  apply point_ext h
  apply (sq_eq_sq_iff p.hy q.hy).mp
  have := p.unit
  have := q.unit
  grind only

theorem from_y {p q : Point} (h : p.y = q.y) : p = q := by
  apply point_ext _ h
  apply (sq_eq_sq_iff p.hx q.hx).mp
  have := p.unit
  have := q.unit
  grind only

theorem y_zero {p : Point} (h : p.y = 0) : angle p = 0 := by
  rw [from_y (q := east) h,angle_east]

def Unit (x : Real) := -1 ≤ x ∧ x ≤ 1
def Quadrants (x : Real) := -quarterLength ≤ x ∧ x ≤ quarterLength
def OpenQuadrants (x : Real) := -quarterLength < x ∧ x < quarterLength

theorem open_closed {x} (h : OpenQuadrants x) : Quadrants x :=
  ⟨.inl h.1,.inl h.2⟩

theorem unit_of_square {x : Real} (h : x*x ≤ 1) : Unit x := by
  have a : x ≤ 1 := sq_le (.inl zero_lt_one) (by simpa using h)
  have b : -x ≤ 1 := sq_le (.inl zero_lt_one) (by grind only)
  exact ⟨by grind only,a⟩

theorem cos_unit (t : Real) : Unit (cos t) :=
  unit_of_square (by have := cos_sq_sin_sq t; have := nn_sq (sin t); grind only)

theorem sin_unit (t : Real) : Unit (sin t) :=
  unit_of_square (by have := cos_sq_sin_sq t; have := nn_sq (cos t); grind only)

theorem signed_angle {x} (h : Quadrants x) :
    (∃ p, x = angle p) ∨ (∃ p, x = -angle p) := by
  obtain ⟨l,u⟩ := h
  by_cases pos : 0 ≤ x
  · exact .inl ⟨pointAt x pos u,(angle_pointAt ..).symm⟩
  have low : 0 ≤ -x := by grind only
  have top : -x ≤ quarterLength := by grind only
  exact .inr ⟨pointAt (-x) low top,by rw [angle_pointAt,neg_neg]⟩

theorem upper_angle_exists {x : Real} (lo : 0 ≤ x) (hi : x ≤ pi) :
    (∃ p, x = angle p) ∨ (∃ p, x = pi-angle p) := by
  by_cases small : x ≤ quarterLength
  · exact .inl ⟨pointAt x lo small,(angle_pointAt ..).symm⟩
  have := pi_eq
  have low : 0 ≤ pi-x := by grind only
  have top : pi-x ≤ quarterLength := by grind only
  exact .inr ⟨pointAt (pi-x) low top,by rw [angle_pointAt,sub_sub]⟩

theorem sin_injective {x y} (hx : Quadrants x) (hy : Quadrants y)
    (eq : sin x = sin y) : x = y := by
  rcases signed_angle hx with ⟨p,rfl⟩|⟨p,rfl⟩ <;>
    rcases signed_angle hy with ⟨q,rfl⟩|⟨q,rfl⟩ <;>
      simp only [sin,direct_angle,direct_neg,flipY,plane] at eq
  · rw [from_y eq]
  · have := p.hy; have := q.hy
    rw [y_zero (p := p) (by grind only),y_zero (p := q) (by grind only),neg_zero]
  · have := p.hy; have := q.hy
    rw [y_zero (p := p) (by grind only),y_zero (p := q) (by grind only),neg_zero]
  · rw [from_y (p := p) (q := q) (by grind only)]

theorem cos_injective {x y} (hx : 0 ≤ x ∧ x ≤ pi) (hy : 0 ≤ y ∧ y ≤ pi)
    (eq : cos x = cos y) : x = y := by
  rcases upper_angle_exists hx.1 hx.2 with ⟨p,rfl⟩|⟨p,rfl⟩ <;>
    rcases upper_angle_exists hy.1 hy.2 with ⟨q,rfl⟩|⟨q,rfl⟩ <;>
      simp only [cos,direct_angle,direct_reflect,flipX,plane] at eq
  · rw [from_x eq]
  · have := p.hx; have := q.hx
    rw [x_zero (p := p) (by grind only),x_zero (p := q) (by grind only),pi_eq]
    grind only
  · have := p.hx; have := q.hx
    rw [x_zero (p := p) (by grind only),x_zero (p := q) (by grind only),pi_eq]
    grind only
  · rw [from_x (p := p) (q := q) (by grind only)]

theorem cos_pos {t} (h : OpenQuadrants t) : 0 < cos t := by
  have ⟨a,b⟩ := h
  rcases signed_angle (open_closed h) with ⟨p,rfl⟩|⟨p,rfl⟩ <;>
    simp only [cos,direct_angle,direct_neg,flipY,plane] <;>
      rcases p.hx with l|l
  · exact l
  · rw [x_zero l.symm] at b; exact False.elim (lt_irrefl _ b)
  · exact l
  · rw [x_zero l.symm] at a; exact False.elim (lt_irrefl _ a)

theorem tan_injective {x y} (hx : OpenQuadrants x) (hy : OpenQuadrants y)
    (eq : tan x (ne_of_pos (cos_pos hx)) = tan y (ne_of_pos (cos_pos hy))) : x = y := by
  apply sin_injective (open_closed hx) (open_closed hy)
  let z := tan y (ne_of_pos (cos_pos hy))
  have a : z*cos x = sin x := by unfold z;rw [← eq,tan_mul_cos]
  have b : z*cos y = sin y := tan_mul_cos _ _
  have unique (t) (e : z*cos t = sin t) : cos t * cos t * (1+z*z) = 1 := by
    have h := cos_sq_sin_sq t
    rw [← e] at h
    grind only
  have nz : 1+z*z ≠ 0 := by have := nn_sq z; grind only
  have same := (sq_eq_sq_iff (.inl (cos_pos hx)) (.inl (cos_pos hy))).mp
    (cancel nz ((unique x a).trans (unique y b).symm))
  rw [← a,← b,same]

theorem complement {x} (h : Unit x) : 0 ≤ 1-x*x := by
  have ⟨l,u⟩ := h
  have := mul_nonneg (show 0 ≤ 1-x by grind only) (show 0 ≤ 1+x by grind only)
  grind only

theorem ordinate (x : Real) (h : Unit x) : ∃ p : Point, p.y = x ∨ p.y = -x := by
  obtain ⟨a,p,e⟩ := sqrt_exists _ (complement h)
  by_cases n : 0 ≤ x
  · exact ⟨⟨a,x,p,n,by grind only⟩,.inl rfl⟩
  exact ⟨⟨a,-x,p,by grind only,by grind only⟩,.inr rfl⟩

theorem exists_asin (x : Real) (h : Unit x) : ∃ t, Quadrants t ∧ sin t = x := by
  obtain ⟨p,g⟩ := ordinate x h
  have ⟨l,u⟩ := angle_range p
  rcases g with g|g
  · exact ⟨angle p,⟨by grind only,u⟩,by rw [sin,direct_angle];exact g⟩
  exact ⟨-angle p,⟨by grind only,by grind only⟩,by simp [sin,direct_neg,plane,flipY,g]⟩

theorem exists_acos (x : Real) (h : Unit x) : ∃ t, (0 ≤ t ∧ t ≤ pi) ∧ cos t = x := by
  obtain ⟨p,g⟩ := ordinate x h
  let q : Point := ⟨p.y,p.x,p.hy,p.hx,by rw [add_comm,p.unit]⟩
  have ⟨l,u⟩ := angle_range q
  have := pi_eq
  rcases g with g|g
  · exact ⟨angle q,⟨l,by grind only⟩,by rw [cos,direct_angle];exact g⟩
  exact ⟨pi-angle q,⟨by grind only,by grind only⟩,by simp [cos,direct_reflect,plane,flipX,q,g]⟩

theorem slope_nonnegative (x : Real) (px : 0 ≤ x) :
    ∃ p : Point, angle p < quarterLength ∧ x*p.x = p.y := by
  have pos : 0 < 1+x*x := by have := nn_sq x;grind only
  obtain ⟨r,b,s⟩ := sqrt_exists _ (.inl pos)
  have pr : 0 < r := (sq_lt_sq_iff (le_refl 0) b).mp (by rw [zero_mul,s]; exact pos)
  let a := divide 1 r (ne_of_pos pr)
  have e : a*r = 1 := divide_mul ..
  have pa : 0 < a := by rw [← mul_lt_iff pr,zero_mul,e];exact zero_lt_one
  have unit : a*a + x*a*(x*a) = 1 := by
    rw [show a*a+x*a*(x*a)=a*a*(1+x*x) by grind only,← s,
      show a*a*(r*r)=a*r*(a*r) by grind only,e,one_mul]
  let p : Point := ⟨a,x*a,.inl pa,mul_nonneg px (.inl pa),unit⟩
  refine ⟨p,?_,rfl⟩
  rcases (angle_range p).2 with h|h
  · exact h
  have q := angle_inj (h.trans angle_north.symm)
  have : a = 0 := congrArg Point.x q
  exact False.elim (ne_of_pos pa this)

theorem exists_atan (x : Real) : ∃ t, OpenQuadrants t ∧ x*cos t = sin t := by
  by_cases h : 0 ≤ x
  · obtain ⟨p,g,e⟩ := slope_nonnegative x h
    have := (angle_range p).1
    exact ⟨angle p,⟨by grind only,g⟩,by rw [cos,sin,direct_angle];exact e⟩
  obtain ⟨p,g,e⟩ := slope_nonnegative (-x) (by grind only)
  have := (angle_range p).1
  refine ⟨-angle p,⟨by grind only,by grind only⟩,?_⟩
  simp only [sin,cos,direct_neg,flipY,plane]
  grind only

end Trig

/-- Principal inverse sine, measured in radians in [−π/2,π/2]. -/
def asin (x : Real) (h : Trig.Unit x) := (Trig.exists_asin x h).choose

/-- Principal inverse cosine, measured in radians in [0,π]. -/
def acos (x : Real) (h : Trig.Unit x) := (Trig.exists_acos x h).choose

/-- Principal inverse tangent, measured in radians in (−π/2,π/2). -/
def atan (x : Real) := (Trig.exists_atan x).choose

theorem asin_range (x h) : Trig.Quadrants (asin x h) := (Trig.exists_asin x h).choose_spec.1
theorem acos_range (x h) : 0 ≤ acos x h ∧ acos x h ≤ pi := (Trig.exists_acos x h).choose_spec.1
theorem atan_range (x) : Trig.OpenQuadrants (atan x) := (Trig.exists_atan x).choose_spec.1

theorem sin_asin (x h) : sin (asin x h) = x := (Trig.exists_asin x h).choose_spec.2
theorem cos_acos (x h) : cos (acos x h) = x := (Trig.exists_acos x h).choose_spec.2
theorem tan_atan (x) : tan (atan x) (ne_of_pos (Trig.cos_pos (atan_range x))) = x :=
  divide_unique _ (Trig.exists_atan x).choose_spec.2

theorem asin_sin {x} (h : Trig.Quadrants x) : asin (sin x) (Trig.sin_unit x) = x :=
  Trig.sin_injective (asin_range ..) h (sin_asin ..)

theorem acos_cos {x} (h : 0 ≤ x ∧ x ≤ pi) : acos (cos x) (Trig.cos_unit x) = x :=
  Trig.cos_injective (acos_range ..) h (cos_acos ..)

theorem atan_tan {x} (h : Trig.OpenQuadrants x) : atan (tan x (ne_of_pos (Trig.cos_pos h))) = x :=
  Trig.tan_injective (atan_range _) h (tan_atan ..)

theorem atan_nonnegative {x} (h : 0 ≤ x) : 0 ≤ atan x := by
  obtain ⟨p,g,e⟩ := Trig.slope_nonnegative x h
  have lo := (angle_range p).1
  have openQ : Trig.OpenQuadrants (angle p) := ⟨by grind only,g⟩
  have eq : tan (angle p) (ne_of_pos (Trig.cos_pos openQ)) = x :=
    divide_unique _ (by rw [cos,sin,direct_angle]; exact e)
  rwa [← eq,atan_tan openQ]

end
end Ecma262.ValueDomain.Real
