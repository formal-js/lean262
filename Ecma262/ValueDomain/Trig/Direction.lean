module

public import Ecma262.ValueDomain.Trig.Radians

@[expose] public section

namespace Ecma262.ValueDomain.Real
open scoped Algebra
noncomputable section
namespace Circle

def pointAt (t : Real) (l : 0 ≤ t) (u : t ≤ quarterLength) := (angle_onto l u).choose

theorem angle_pointAt (t l u) : angle (pointAt t l u) = t := (angle_onto l u).choose_spec

theorem pointAt_angle (p : Point) (l u) : pointAt (angle p) l u = p :=
  angle_inj (angle_pointAt ..)

def plane (p : Point) : Plane := ⟨p.x,p.y⟩
def flipX (v : Plane) : Plane := ⟨-v.x,v.y⟩
def flipY (v : Plane) : Plane := ⟨v.x,-v.y⟩

open Classical in
/-- Reflect the first-quadrant arc about the vertical diameter. -/
def upper (t : Real) (l : 0 ≤ t) (u : t ≤ pi) : Plane :=
  if h : t ≤ quarterLength then plane (pointAt t l h)
  else flipX (plane (pointAt (pi-t) (by grind only) (by have := pi_eq; grind only)))

theorem upper_angle (p) (l u) : upper (angle p) l u = plane p := by
  rw [upper,dite_eq_left (angle_range p).2,pointAt_angle]

theorem upper_reflect (p) (l u) : upper (pi-angle p) l u = flipX (plane p) := by
  have b := (angle_range p).2
  have := pi_eq
  unfold upper
  split
  next h =>
    have e : angle p = angle north := by rw [angle_north]; grind only
    obtain rfl := angle_inj e
    have f : pi-angle north = angle north := by rw [angle_north]; grind only
    have q : ∀ l u, pointAt (pi-angle north) l u = north :=
      fun _ _ => angle_inj ((angle_pointAt ..).trans f)
    rw [q]; simp [flipX,plane,north]
  have q : ∀ l u, pointAt (pi-(pi-angle p)) l u = p :=
    fun _ _ => angle_inj ((angle_pointAt ..).trans (sub_sub ..))
  rw [q]

theorem upper_zero (l u) : upper 0 l u = plane east := by
  have q : ∀ a b, pointAt 0 a b = east :=
    fun _ _ => angle_inj ((angle_pointAt ..).trans angle_east.symm)
  rw [upper,dite_eq_left (.inl quarter_pos),q]

theorem upper_pi (l u) : upper pi l u = flipX (plane east) := by
  have h := upper_reflect east (l := by rw [angle_east]; grind only) (u := by rw [angle_east];grind only)
  simp only [angle_east,sub_eq_add_neg,neg_zero,add_zero] at h
  exact h

open Classical in
/-- Reflect the upper semicircle in the horizontal diameter to give
clockwise travel for negative angles. -/
def heading (t : Real) (l : -pi ≤ t) (u : t ≤ pi) : Plane :=
  if p : 0 ≤ t then upper t p u else flipY (upper (-t) (by grind only) (by grind only))

theorem heading_positive (t l u) (p : 0 ≤ t) : heading t l u = upper t p u := by
  rw [heading,dite_eq_left p]

theorem heading_negative (t l u) (p : t ≤ 0) : heading t l u =
    flipY (upper (-t) (by grind only) (by grind only)) := by
  unfold heading
  split
  next h =>
    obtain rfl := le_antisymm p h
    simp only [neg_zero,upper_zero]
    simp [flipY,plane,east]
  rfl

theorem endpoints (l₁ u₁ l₂ u₂) : heading pi l₁ u₁ = heading (-pi) l₂ u₂ := by
  have := pi_pos
  rw [heading_positive _ _ _ (.inl pi_pos),heading_negative _ _ _ (by grind only)]
  simp only [neg_neg,upper_pi]
  simp [flipY,flipX,plane,east]

theorem period_positive : 0 < 2*pi := by have := pi_pos; grind only

def principal (x : Real) :=
  modulo (x+pi) (2*pi) (ne_of_pos period_positive) - pi

theorem principal_spec (x) :
    -pi ≤ principal x ∧ principal x < pi ∧ ∃ k : Int, x-principal x = ofInt k * (2*pi) := by
  have h := modulo_spec (x+pi) (2*pi) (ne_of_pos period_positive)
  obtain ⟨(⟨p,l⟩|⟨p,_⟩),lt,k,e⟩ := h
  · rw [abs_nonnegative l,abs_nonnegative (.inl p)] at lt
    rw [← ofInt_mul] at e
    unfold principal
    exact ⟨by grind only,by grind only,k,by grind only⟩
  have := period_positive
  grind only

theorem principal_unique {x t : Real} (l : -pi ≤ t) (u : t < pi) {k : Int}
    (e : x-t = ofInt k * (2*pi)) : principal x = t := by
  have p : 0 ≤ t+pi := by grind only
  have h : modulo (x+pi) (2*pi) (ne_of_pos period_positive) = t+pi := by
    rw [modulo_characterization]
    refine ⟨.inl ⟨period_positive,p⟩,?_,k,by grind only⟩
    rw [abs_nonnegative p,abs_nonnegative (.inl period_positive)]
    grind only
  unfold principal
  rw [h]
  grind only

def direction (x : Real) : Plane :=
  heading (principal x) (principal_spec x).1 (.inl (principal_spec x).2.1)

theorem direct (t : Real) (l : -pi ≤ t) (u : t ≤ pi) : direction t = heading t l u := by
  rcases u with h|rfl
  · have e := principal_unique (x := t) l h (k := 0) (by change t-t = 0 * _;simp)
    unfold direction
    simp only [e]
  have := pi_pos
  have e := principal_unique (x := pi) (t := -pi) (by grind only) (by grind only)
    (k := 1) (by change pi- -pi = 1 * _;grind only)
  unfold direction
  simp only [e]
  exact (endpoints ..).symm

theorem periodic (x : Real) (n : Int) : direction (x + ofInt n * (2*pi)) = direction x := by
  obtain ⟨l,u,k,e⟩ := principal_spec x
  have h := principal_unique (x := x + ofInt n * (2*pi)) l u (k := k+n)
    (by rw [ofInt_add];grind only)
  unfold direction
  simp only [h]

theorem direct_angle (p : Point) : direction (angle p) = plane p := by
  have ⟨lo,hi⟩ := angle_range p
  have := pi_eq
  rw [direct _ (by grind only) (by grind only),heading_positive _ _ _ lo,upper_angle]

theorem direct_neg (p : Point) : direction (-angle p) = flipY (plane p) := by
  have ⟨lo,hi⟩ := angle_range p
  have := pi_eq
  rw [direct _ (by grind only) (by grind only),heading_negative _ _ _ (by grind only)]
  simp only [neg_neg,upper_angle]

theorem direct_reflect (p : Point) : direction (pi-angle p) = flipX (plane p) := by
  have ⟨lo,hi⟩ := angle_range p
  have := pi_eq
  rw [direct _ (by grind only) (by grind only),heading_positive _ _ _ (by grind only),upper_reflect]

theorem direct_both (p : Point) : direction (-(pi-angle p)) = flipY (flipX (plane p)) := by
  have ⟨lo,hi⟩ := angle_range p
  have := pi_eq
  rw [direct _ (by grind only) (by grind only),heading_negative _ _ _ (by grind only)]
  simp only [neg_neg,upper_reflect]

theorem unit_direction (x : Real) :
    (direction x).x*(direction x).x + (direction x).y*(direction x).y = 1 := by
  have u (t l h) : (upper t l h).x*(upper t l h).x + (upper t l h).y*(upper t l h).y = 1 := by
    unfold upper
    split <;> simp only [plane,flipX,neg_mul,mul_neg,neg_neg] <;> exact Point.unit _
  unfold direction heading
  split
  · exact u ..
  simp only [flipY,neg_mul,mul_neg,neg_neg]
  exact u ..

theorem x_zero {p : Point} (h : p.x = 0) : angle p = quarterLength := by
  have y : p.y = 1 := (sq_eq_sq_iff p.hy (.inl zero_lt_one)).mp (by
    have := p.unit; grind only)
  rw [point_ext (q := north) h y,angle_north]

theorem upper_zero_cos (t l u) (h : (upper t l u).x = 0) : t = quarterLength := by
  unfold upper at h
  split at h
  next p => exact (angle_pointAt t l p).symm.trans (x_zero h)
  next p =>
    simp only [flipX,plane] at h
    have e := (angle_pointAt _ _ _).symm.trans (x_zero (p := pointAt (pi-t)
      (by grind only) (by have := pi_eq; grind only)) (by grind only))
    have := pi_eq
    grind only

end Circle
open Circle

/-- Trigonometric functions of an exact mathematical argument in radians. -/
def cos (x : Real) := (direction x).x
def sin (x : Real) := (direction x).y
def tan (x : Real) (h : cos x ≠ 0) := divide (sin x) (cos x) h

theorem cos_sq_sin_sq (x : Real) : x.cos*x.cos + x.sin*x.sin = 1 := unit_direction x
theorem tan_mul_cos (x h) : tan x h * cos x = sin x := divide_mul ..

theorem cos_zero : cos 0 = 1 := by rw [← angle_east,cos,direct_angle];rfl
theorem sin_zero : sin 0 = 0 := by simpa only [angle_east] using
  (show sin (angle east) = 0 by rw [sin,direct_angle];rfl)

theorem cos_periodic (x : Real) (n : Int) : cos (x+ofInt n*(2*pi)) = cos x :=
  congrArg Plane.x (periodic x n)

theorem sin_periodic (x : Real) (n : Int) : sin (x+ofInt n*(2*pi)) = sin x :=
  congrArg Plane.y (periodic x n)

/-- A tangent pole forces an exact odd multiple of π after doubling. -/
theorem pole {x : Real} (h : cos x = 0) : ∃ k : Int, k ≠ 0 ∧ 2*x = ofInt k * pi := by
  obtain ⟨lo,hi,n,e⟩ := principal_spec x
  have eq := pi_eq
  unfold cos direction heading at h
  split at h
  next p =>
    have := upper_zero_cos _ _ _ h
    refine ⟨(n+n)+(n+n)+1,by omega,?_⟩
    rw [ofInt_add,ofInt_add,ofInt_add]
    change _ = (_ + (1:Real))*pi
    grind only
  next p =>
    have := upper_zero_cos _ _ _ h
    refine ⟨(n+n)+(n+n)-1,by omega,?_⟩
    rw [ofInt_sub,ofInt_add,ofInt_add]
    change _ = (_ - (1:Real))*pi
    grind only

end
end Ecma262.ValueDomain.Real
