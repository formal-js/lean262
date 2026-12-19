module

public import Ecma262.ValueDomain.Pi

@[expose] public section

namespace Ecma262.ValueDomain.Real.Circle
open scoped Algebra
noncomputable section

theorem east_before (p : Point) : Before east p :=
  (arc ⟨0,0⟩ 1 .first).initial p

theorem before_north (p : Point) : Before p north :=
  (arc ⟨0,0⟩ 1 .first).final p

theorem Before.increasing {p q} (ord : Before p q) : p.y ≤ q.y := by
  apply sq_le q.hy
  have h := ord.decreasing
  have a := mul_le_mul_nonneg h q.hx
  have b := mul_le_mul_left_nonneg p.hx h
  have := p.unit
  have := q.unit
  grind only

theorem point_ext {p q : Point} (x : p.x = q.x) (y : p.y = q.y) : p = q := by
  cases p; cases q
  congr

/-- The sum of the distances travelled along the two coordinate axes
from (1,0). This is an auxiliary parameter, not an angle. -/
def travel (p : Point) : Real := 1-p.x+p.y

theorem travel_east : travel east = 0 := by simp [travel,east]
theorem travel_north : travel north = 2 := by unfold travel north; grind only

theorem Before.mono {p q} (h : Before p q) : travel p ≤ travel q := by
  have := h.decreasing
  have := h.increasing
  unfold travel
  grind only

theorem travel_inj {p q} (e : travel p = travel q) : p = q := by
  unfold travel at e
  rcases before_total p q with h|h <;>
    have := h.decreasing <;> have := h.increasing <;> apply point_ext <;> grind only

theorem travel_le (p q) : travel p ≤ travel q ↔ Before p q := by
  refine ⟨fun h => ?_,Before.mono⟩
  rcases before_total p q with g|g
  · exact g
  obtain rfl := travel_inj (le_antisymm h g.mono)
  exact g

theorem travel_range (p) : 0 ≤ travel p ∧ travel p ≤ 2 := by
  rw [← travel_east,← travel_north]
  exact ⟨(east_before p).mono,(before_north p).mono⟩

/-- For every t in [0,2] the line y−x = t−1 meets the quadrant. -/
theorem travel_onto {t : Real} (lo : 0 ≤ t) (hi : t ≤ 2) : ∃ p, travel p = t := by
  let z := t-1
  have l : -1 ≤ z := by unfold z; grind only
  have h : z ≤ 1 := by unfold z; grind only
  have e : z*z ≤ 1 := by
    have := mul_nonneg (show 0 ≤ 1-z by grind only) (show 0 ≤ 1+z by grind only)
    grind only
  obtain ⟨s,p,sq⟩ := sqrt_exists (2-z*z) (by grind only)
  have a : z ≤ s := sq_le p (by grind only)
  have b : -z ≤ s := sq_le p (by grind only)
  have two : (2:Real) ≠ 0 := by grind only
  let x := divide (s-z) 2 two
  let y := divide (s+z) 2 two
  have ex : x*2 = s-z := divide_mul ..
  have ey : y*2 = s+z := divide_mul ..
  have unit : x*x+y*y = 1 := by
    have e1 := congrArg (fun u : Real => u*u) ex
    have e2 := congrArg (fun u : Real => u*u) ey
    grind only
  refine ⟨⟨x,y,by grind only,by grind only,unit⟩,?_⟩
  change 1-x+y = t
  unfold z at *
  grind only

theorem chord_le {p q} (h : Before p q) : chord p q ≤ travel q - travel p := by
  apply sq_le ((le_sub_iff ..).mpr (by rw [zero_add]; exact h.mono))
  rw [chord_sq]
  have e := mul_nonneg (show 0 ≤ p.x-q.x by have := h.decreasing; grind only)
    (show 0 ≤ q.y-p.y by have := h.increasing; grind only)
  unfold travel
  grind only

theorem Polygon.travel_bound {p q s} (h : Polygon p q s) : s ≤ travel q - travel p := by
  induction h with
  | single ord => exact chord_le ord
  | cons ord _ ih => have := chord_le ord; grind only

theorem angle_exists (p : Point) :
    ∃ t, (∀ s, Polygon east p s → s ≤ t) ∧
      (∀ b, (∀ s, Polygon east p s → s ≤ b) → t ≤ b) :=
  complete _ ⟨_,Polygon.single (east_before p)⟩ ⟨_,fun _ h => h.travel_bound⟩

/-- The angle of a point in radians is the length of the unit arc
from the easternmost point, measured by arbitrary inscribed partitions. -/
def angle (p : Point) := (angle_exists p).choose

theorem angle_upper {p s} (h : Polygon east p s) : s ≤ angle p :=
  (angle_exists p).choose_spec.1 _ h

theorem angle_least {p b} (h : ∀ s, Polygon east p s → s ≤ b) : angle p ≤ b :=
  (angle_exists p).choose_spec.2 _ h

theorem angle_bounds {p q} (h : Before p q) :
    chord p q ≤ angle q - angle p ∧ angle q - angle p ≤ travel q - travel p := by
  constructor
  · rw [le_sub_iff,add_comm,← le_sub_iff]
    apply angle_least
    intro s g
    rw [le_sub_iff]
    exact angle_upper (g.append (.single h))
  rw [sub_le_iff]
  apply angle_least
  intro s g
  obtain ⟨a,b,l,r,e⟩ := g.split (east_before p) h
  have := r.travel_bound
  have := angle_upper l
  grind only

theorem angle_mono {p q} (h : Before p q) : angle p ≤ angle q := by
  have := (angle_bounds h).1
  have := chord_nn p q
  grind only

theorem angle_east : angle east = 0 := by
  apply le_antisymm
  · apply angle_least
    intro s h
    simpa only [sub_self] using h.travel_bound
  exact le_trans (chord_nn ..) (angle_upper (.single (east_before _)))

theorem angle_north : angle north = quarterLength :=
  le_antisymm (angle_least (fun _ h => quarter_upper h)) (quarter_least (fun _ h => angle_upper h))

theorem angle_range (p) : 0 ≤ angle p ∧ angle p ≤ quarterLength := by
  rw [← angle_east,← angle_north]
  exact ⟨angle_mono (east_before p),angle_mono (before_north p)⟩

theorem angle_inj {p q} (e : angle p = angle q) : p = q := by
  have a : chord p q ≤ 0 := by
    rcases before_total p q with h|h
    · simpa only [e,sub_self] using (angle_bounds h).1
    have swap : chord p q = chord q p := by
      apply (sq_eq_sq_iff (chord_nn ..) (chord_nn ..)).mp
      rw [chord_sq,chord_sq]
      grind only
    rw [swap]
    simpa only [e,sub_self] using (angle_bounds h).1
  have z := chord_sq p q
  rw [le_antisymm a (chord_nn ..),zero_mul] at z
  have zero {x : Real} (h : x*x = 0) : x = 0 := by
    by_cases e : x = 0
    · exact e
    exact cancel e (by rw [zero_mul];exact h)
  have := nn_sq (p.x-q.x)
  have := nn_sq (p.y-q.y)
  have ex := zero (x := p.x-q.x) (by grind only)
  have ey := zero (x := p.y-q.y) (by grind only)
  apply point_ext <;> grind only

/-- Every angle in the quadrant occurs. Take the supremum of the travel
parameters below it. The chord bounds rule out a jump in either direction. -/
theorem angle_onto {x : Real} (lo : 0 ≤ x) (hi : x ≤ quarterLength) :
    ∃ p, angle p = x := by
  let S (s : Real) := ∃ p, travel p = s ∧ angle p ≤ x
  have base : S 0 := ⟨east,travel_east,by rwa [angle_east]⟩
  have high (s) (h : S s) : s ≤ 2 := by
    obtain ⟨q,rfl,_⟩ := h
    exact (travel_range q).2
  obtain ⟨s,bound,least⟩ := complete S ⟨0,base⟩ ⟨2,high⟩
  obtain ⟨p,rfl⟩ := travel_onto (bound _ base) (least _ high)
  refine ⟨p,le_antisymm ?_ ?_⟩
  · have top : travel p ≤ travel p - angle p + x := by
      apply least
      rintro _ ⟨q,rfl,e⟩
      have := (angle_bounds ((travel_le q p).mp (bound _ ⟨q,rfl,e⟩))).2
      grind only
    grind only
  rcases trichotomy x (angle p) with l|e|l
  · exact .inl l
  · exact .inr e
  have a := (travel_range p).1
  have b := (angle_bounds (before_north p)).2
  rw [angle_north,travel_north] at b
  obtain ⟨q,g⟩ := travel_onto (t := travel p + x - angle p) (by grind only) (by grind only)
  have f := (angle_bounds ((travel_le p q).mp (by grind only))).2
  have := bound _ ⟨q,rfl,by grind only⟩
  grind only

theorem quarter_pos : 0 < quarterLength := Real.Circle.quarterLength_pos

theorem pi_eq : pi = 2 * quarterLength := rfl

theorem pi_pos : 0 < pi := Real.pi_positive

end
end Ecma262.ValueDomain.Real.Circle
