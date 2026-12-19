module

public import Ecma262.ValueDomain.Pi.Definition
public import Ecma262.ValueDomain.Pi.ArcLength

@[expose] public section

namespace Ecma262.ValueDomain.Real.Circle
open scoped Algebra
noncomputable section

inductive Quadrant where | first | second | third | fourth

def Quadrant.rotate (p : Point) : Quadrant → Plane
  | .first => ⟨p.x,p.y⟩
  | .second => ⟨-p.y,p.x⟩
  | .third => ⟨-p.x,-p.y⟩
  | .fourth => ⟨p.y,-p.x⟩

def position (c : Plane) (r : Real) (i : Quadrant) (p : Point) : Plane :=
  let v := i.rotate p
  ⟨c.x + r*v.x,c.y + r*v.y⟩

def arc (c : Plane) (r : Real) (i : Quadrant) : Curve Point where
  place := position c r i
  order := Before
  first := east
  last := north
  initial p := by
    simp only [Before,det,east,one_mul,zero_mul]
    have := p.hy
    grind only
  final p := by
    simp only [Before,det,north,mul_one,mul_zero]
    have := p.hx
    grind only

abbrev Parameter := (Point ⊕ Point) ⊕ (Point ⊕ Point)

/-- One counterclockwise traversal starting at the easternmost point,
with the center translated to c and radius r. -/
def full (c : Plane) (r : Real) : Curve Parameter :=
  let f := arc c r
  ((f .first).concat (f .second)).concat ((f .third).concat (f .fourth))

theorem on_circle (c : Plane) (r : Real) (i : Quadrant) (p : Point) :
    let z := position c r i p
    (z.x-c.x)*(z.x-c.x) + (z.y-c.y)*(z.y-c.y) = r*r := by
  have h := p.unit
  cases i <;> simp only [position,Quadrant.rotate] <;> grind only

theorem unit_param (u v : Real) (eq : u*u+v*v = 1) :
    ∃ i p, Quadrant.rotate p i = ⟨u,v⟩ := by
  by_cases pu : 0 ≤ u
  · by_cases pv : 0 ≤ v
    · exact ⟨.first,⟨u,v,pu,pv,eq⟩,rfl⟩
    exact ⟨.fourth,⟨-v,u,by grind only,pu,by grind only⟩,by simp [Quadrant.rotate]⟩
  by_cases pv : 0 ≤ v
  · exact ⟨.second,⟨v,-u,pv,by grind only,by grind only⟩,by simp [Quadrant.rotate]⟩
  exact ⟨.third,⟨-u,-v,by grind only,by grind only,by grind only⟩,by simp [Quadrant.rotate]⟩

/-- The parameter range is exactly the Euclidean circle, including all
four axes. No density or continuity assumption is needed. -/
theorem range_iff (c : Plane) {r : Real} (pr : 0 < r) (z : Plane) :
    (∃ t, (full c r).place t = z) ↔
      (z.x-c.x)*(z.x-c.x) + (z.y-c.y)*(z.y-c.y) = r*r := by
  constructor
  · rintro ⟨(p|p)|(p|p),rfl⟩
    · exact on_circle c r .first p
    · exact on_circle c r .second p
    · exact on_circle c r .third p
    exact on_circle c r .fourth p
  intro h
  let u := divide (z.x-c.x) r (ne_of_pos pr)
  let v := divide (z.y-c.y) r (ne_of_pos pr)
  have ex : u*r = z.x-c.x := divide_mul ..
  have ey : v*r = z.y-c.y := divide_mul ..
  have eq : u*u+v*v = 1 := by
    apply cancel (ne_of_pos (mul_pos pr pr))
    rw [show (u*u+v*v)*(r*r) = u*r*(u*r)+v*r*(v*r) by grind only,ex,ey,one_mul,h]
  obtain ⟨i,p,e⟩ := unit_param u v eq
  have atZ : position c r i p = z := by
    simp only [position,e]
    rw [mul_comm r u,mul_comm r v,ex,ey,add_comm c.x,add_comm c.y,sub_add_cancel,sub_add_cancel]
  cases i with
  | first => exact ⟨.inl (.inl p),atZ⟩
  | second => exact ⟨.inl (.inr p),atZ⟩
  | third => exact ⟨.inr (.inl p),atZ⟩
  | fourth => exact ⟨.inr (.inr p),atZ⟩

theorem distance_arc (c : Plane) {r : Real} (pr : 0 < r) (i : Quadrant) (p q : Point) :
    dist ((arc c r i).place p) ((arc c r i).place q) = chord p q * r := by
  apply (sq_eq_sq_iff (dist_nn ..) (mul_nonneg (chord_nn ..) (.inl pr))).mp
  rw [dist_sq,show ∀ x y : Real, x*y*(x*y) = x*x*(y*y) by intros; grind only,chord_sq]
  cases i <;> simp only [arc,position,Quadrant.rotate] <;> grind only

theorem scaled {p q s} (h : Polygon p q s) (c : Plane) {r : Real} (pr : 0 < r) (i : Quadrant) :
    (arc c r i).Path p q (s*r) := by
  induction h with
  | single ord => rw [← distance_arc c pr i]; exact .single ord
  | cons ord _ ih => rw [add_mul,← distance_arc c pr i]; exact .cons ord ih

theorem unscaled {c r i p q s} (h : (arc c r i).Path p q s) (pr : 0 < r) :
    ∃ x, Polygon p q x ∧ x*r = s := by
  induction h with
  | single ord => exact ⟨_,.single ord,(distance_arc c pr i _ _).symm⟩
  | cons ord _ ih =>
    obtain ⟨x,t,e⟩ := ih
    exact ⟨_,.cons ord t,by rw [add_mul,e,distance_arc _ pr]⟩

theorem arc_length (c : Plane) {r : Real} (pr : 0 < r) (i : Quadrant) :
    (arc c r i).Length (quarterLength*r) := by
  constructor
  · intro s path
    obtain ⟨x,p,rfl⟩ := unscaled path pr
    exact mul_le_mul_nonneg (quarter_upper p) (.inl pr)
  intro u h
  have small : quarterLength ≤ divide u r (ne_of_pos pr) := by
    apply quarter_least
    intro s g
    rw [← mul_le_iff pr,divide_mul]
    exact h _ (scaled g c pr i)
  have := mul_le_mul_nonneg small (.inl pr)
  rwa [divide_mul] at this

theorem Before.decreasing {p q} (h : Before p q) : q.x ≤ p.x := by
  have e : q.x = p.x*dot p q - p.y*det p q := by
    have := p.unit
    unfold dot det
    grind only
  have a := mul_le_mul_left_nonneg p.hx (dot_le p q)
  have b := mul_nonneg p.hy h
  grind only

/-- Along the first quadrant the order used for partitions is precisely
decreasing x. Rotating the curve preserves the traversal order. -/
theorem before_iff (p q : Point) : Before p q ↔ q.x ≤ p.x := by
  refine ⟨Before.decreasing,fun h => ?_⟩
  rcases before_total p q with e|e
  · exact e
  have x := le_antisymm h e.decreasing
  have y := (sq_eq_sq_iff p.hy q.hy).mp (by have := p.unit; have := q.unit; grind only)
  unfold Before det
  rw [x,y]
  grind only

theorem closed (c : Plane) (r : Real) :
    (full c r).place (full c r).last = (full c r).place (full c r).first := by
  simp only [full,Curve.concat,Sum.elim,arc,east,north,position,Quadrant.rotate,neg_zero]

/-- Circumference is measured by the supremum of Euclidean polyline
lengths around the entire circle. Partitions need not contain the
points where the traversal changes quadrant. -/
def Circumference (c : Plane) (r l : Real) := (full c r).Length l

theorem circumference (c : Plane) {r : Real} (pr : 0 < r) :
    Circumference c r (pi * (2*r)) := by
  have a := arc_length c pr .first
  have b := arc_length c pr .second
  have d := arc_length c pr .third
  have e := arc_length c pr .fourth
  have eq : pi*(2*r) = quarterLength*r + quarterLength*r +
      (quarterLength*r + quarterLength*r) := by unfold pi; grind only
  rw [eq]
  refine (a.concat b ?_).concat (d.concat e ?_) ?_ <;>
    simp only [Curve.concat,Sum.elim,arc,east,north,position,Quadrant.rotate,neg_zero]

theorem diameter_pos {r : Real} (pr : 0 < r) : 0 < 2*r := by grind only

theorem radius (c : Plane) {r : Real} (pr : 0 < r) (t : Parameter) :
    dist ((full c r).place t) c = r := by
  apply (sq_eq_sq_iff (dist_nn ..) (.inl pr)).mp
  rw [dist_sq]
  exact (range_iff c pr _).mp ⟨t,rfl⟩

/-- Twice the radius is the maximum distance between any pair of points. -/
theorem diameter (c : Plane) {r : Real} (pr : 0 < r) :
    (∀ u v, dist ((full c r).place u) ((full c r).place v) ≤ 2*r) ∧
    ∃ u v, dist ((full c r).place u) ((full c r).place v) = 2*r := by
  constructor
  · intro u v
    have swap (x y : Plane) : dist x y = dist y x := by
      apply (sq_eq_sq_iff (dist_nn ..) (dist_nn ..)).mp
      rw [dist_sq,dist_sq]
      grind only
    apply le_trans (dist_triangle _ c _)
    rw [swap c,radius c pr u,radius c pr v]
    grind only
  refine ⟨.inl (.inl east),.inr (.inl east),?_⟩
  apply (sq_eq_sq_iff (dist_nn ..) (.inl (diameter_pos pr))).mp
  rw [dist_sq]
  simp only [full,Curve.concat,Sum.elim,arc,east,position,Quadrant.rotate]
  grind only

/-- Characterization independent of both center and radius. -/
theorem ratio {c : Plane} {r l : Real} (pr : 0 < r) (h : Circumference c r l) :
    divide l (2*r) (ne_of_pos (diameter_pos pr)) = pi :=
  divide_unique _ (Curve.Length.unique (circumference c pr) h)

end
end Ecma262.ValueDomain.Real.Circle
