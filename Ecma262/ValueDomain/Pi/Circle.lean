module

public import Ecma262.ValueDomain.Pi.Algebra
public import Ecma262.ValueDomain.Sqrt.Real

@[expose] public section

namespace Ecma262.ValueDomain.Real.Circle
open scoped Algebra
noncomputable section

/-- The closed first quadrant of the unit circle. -/
structure Point where
  x : Real
  y : Real
  hx : 0 ≤ x
  hy : 0 ≤ y
  unit : x*x + y*y = 1

def east : Point := ⟨1,0,.inl zero_lt_one,le_refl _,by simp⟩
def north : Point := ⟨0,1,le_refl _,.inl zero_lt_one,by simp⟩

def dot (p q : Point) := p.x*q.x + p.y*q.y
def det (p q : Point) := p.x*q.y - p.y*q.x

theorem nn_add {a b : Real} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a+b := by
  simpa only [zero_add] using add_le_add ha hb

theorem nn_sq (a : Real) : 0 ≤ a*a := Real.mul_self_nonneg a

theorem sq_le {a b : Real} (pb : 0 ≤ b) (h : a*a ≤ b*b) : a ≤ b := by
  rcases trichotomy a b with e|rfl|e
  · exact .inl e
  · exact le_refl _
  exact False.elim ((lt_iff_not_le ..).mp (sq_lt_sq pb e) h)

theorem dot_nn (p q : Point) : 0 ≤ dot p q :=
  nn_add (mul_nonneg p.hx q.hx) (mul_nonneg p.hy q.hy)

theorem dot_self (p : Point) : dot p p = 1 := p.unit

theorem sums (p q : Point) : dot p q * dot p q + det p q * det p q = 1 := by
  rw [show dot p q * dot p q + det p q * det p q =
      (p.x*p.x+p.y*p.y)*(q.x*q.x+q.y*q.y) by unfold dot det; grind only,
    p.unit,q.unit,mul_one]

theorem dot_le (p q : Point) : dot p q ≤ 1 := by
  apply sq_le (.inl zero_lt_one)
  have := sums p q
  have := nn_sq (det p q)
  grind only

theorem dot_chain (p q r : Point) : dot p r = dot p q * dot q r - det p q * det q r := by
  calc
    _ = dot p r * (q.x*q.x+q.y*q.y) := by rw [q.unit,mul_one]
    _ = _ := by unfold dot det; grind only

theorem det_chain (p q r : Point) : det p r = det p q * dot q r + det q r * dot p q := by
  calc
    _ = det p r * (q.x*q.x+q.y*q.y) := by rw [q.unit,mul_one]
    _ = _ := by unfold dot det; grind only

/-- Counterclockwise order, allowing repeated points. -/
def Before (p q : Point) := 0 ≤ det p q

theorem Before.trans {p q r : Point} (a : Before p q) (b : Before q r) : Before p r := by
  unfold Before
  rw [det_chain p q r]
  exact nn_add (mul_nonneg a (dot_nn ..)) (mul_nonneg b (dot_nn ..))

theorem before_total (p q : Point) : Before p q ∨ Before q p := by
  unfold Before det
  grind only

theorem quarter : Before east north := by
  simp only [Before,det,east,north,one_mul,zero_mul]
  grind only

def chord (p q : Point) :=
  sqrt ((p.x-q.x)*(p.x-q.x) + (p.y-q.y)*(p.y-q.y)) (nn_add (nn_sq _) (nn_sq _))

theorem chord_nn (p q : Point) : 0 ≤ chord p q := sqrt_nonneg ..

theorem chord_sq (p q : Point) :
    chord p q * chord p q = (p.x-q.x)*(p.x-q.x) + (p.y-q.y)*(p.y-q.y) := sqrt_sq ..

theorem chord_dot (p q : Point) : chord p q * chord p q = 2*(1-dot p q) := by
  rw [chord_sq]
  have := p.unit
  have := q.unit
  unfold dot
  grind only

theorem cauchy (a b c d x y : Real) (px : 0 ≤ x) (py : 0 ≤ y)
    (sx : x*x = a*a+b*b) (sy : y*y = c*c+d*d) : a*c+b*d ≤ x*y := by
  apply sq_le (mul_nonneg px py)
  rw [show x*y*(x*y) = x*x*(y*y) by grind only,sx,sy]
  have := nn_sq (a*d-b*c)
  grind only

theorem triangle (p q r : Point) : chord p r ≤ chord p q + chord q r := by
  apply sq_le (nn_add (chord_nn ..) (chord_nn ..))
  have h := cauchy _ _ _ _ _ _ (chord_nn p q) (chord_nn q r) (chord_sq p q) (chord_sq q r)
  rw [show ∀ x y : Real, (x+y)*(x+y) = x*x+y*y+2*(x*y) by intros; grind only,
    chord_sq,chord_sq,chord_sq]
  grind only

theorem chord_bound {p q : Point} (ord : Before p q) : chord p q * dot p q ≤ det p q := by
  apply sq_le ord
  rw [show ∀ x y : Real, x*y*(x*y) = x*x*(y*y) by intros; grind only,chord_dot]
  have h := sums p q
  have e : 0 ≤ 1 + 2*dot p q := by have := dot_nn p q; grind only
  have := mul_nonneg (nn_sq (1-dot p q)) e
  grind only

/-- An arbitrary finite inscribed polygonal path from p to q. Each edge is
measured by Euclidean distance. Consecutive vertices may coincide. -/
inductive Polygon : Point → Point → Real → Prop
  | single {p q} (ord : Before p q) : Polygon p q (chord p q)
  | cons {p q r s} (ord : Before p q) (tail : Polygon q r s) : Polygon p r (chord p q+s)

theorem Polygon.append {p q r x y} (a : Polygon p q x) (b : Polygon q r y) :
    Polygon p r (x+y) := by
  induction a with
  | single e => exact .cons e b
  | cons e _ ih => rw [add_assoc]; exact .cons e (ih b)

theorem Polygon.split {p q r s} (h : Polygon p r s) (pq : Before p q) (qr : Before q r) :
    ∃ l u, Polygon p q l ∧ Polygon q r u ∧ s ≤ l+u := by
  induction h with
  | single _ => exact ⟨_,_,.single pq,.single qr,triangle ..⟩
  | @cons p t r s ord tail ih =>
    rcases before_total q t with qt|tq
    · refine ⟨_,_,.single pq,.cons qt tail,?_⟩
      rw [← add_assoc]
      exact add_le_add (triangle ..) (le_refl _)
    obtain ⟨l,u,a,b,d⟩ := ih tq qr
    refine ⟨_,_,.cons ord a,b,?_⟩
    rw [add_assoc]
    exact add_le_add (le_refl _) d

/-- Every inscribed length is bounded by the tangent of the total angle
when the angle is acute. The undivided inequality also holds at π/2. -/
theorem Polygon.bounds {p r s} (h : Polygon p r s) :
    Before p r ∧ 0 ≤ s ∧ s * dot p r ≤ det p r := by
  induction h with
  | single ord => exact ⟨ord,chord_nn ..,chord_bound ord⟩
  | @cons p q r s ord _ ih =>
    obtain ⟨qr,pos,upper⟩ := ih
    have small : dot p r ≤ dot p q * dot q r := by
      rw [dot_chain p q r,sub_le_iff]
      have := mul_nonneg ord qr
      grind only
    have left := mul_le_mul_nonneg (chord_bound ord) (dot_nn q r)
    have right := mul_le_mul_nonneg upper (dot_nn p q)
    have nonneg := nn_add (chord_nn p q) pos
    refine ⟨ord.trans qr,nonneg,le_trans (mul_le_mul_left_nonneg nonneg small) ?_⟩
    rw [det_chain p q r]
    grind only

theorem div_nn {x y : Real} (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ divide x y (ne_of_pos hy) := by
  apply mul_pos_nonneg hy
  rwa [divide_mul]

/-- Normalize the sum of the endpoints. The two new dot products
are equal to the positive half-angle cosine. -/
theorem bisect {p q} (ord : Before p q) :
    ∃ m, Before p m ∧ Before m q ∧ dot p m = dot m q ∧
      2*(dot p m * dot p m) = 1+dot p q := by
  have pos : 0 < 2*(1+dot p q) := by have := dot_nn p q; grind only
  let t := sqrt (2*(1+dot p q)) (.inl pos)
  have tsq : t*t = 2*(1+dot p q) := sqrt_sq ..
  have pt : 0 < t := (sq_lt_sq_iff (le_refl _) (sqrt_nonneg ..)).mp (by
    rw [zero_mul,tsq];exact pos)
  let x := divide (p.x+q.x) t (ne_of_pos pt)
  let y := divide (p.y+q.y) t (ne_of_pos pt)
  have ex : x*t = p.x+q.x := divide_mul ..
  have ey : y*t = p.y+q.y := divide_mul ..
  have unit : x*x+y*y = 1 := by
    apply cancel (ne_of_pos (mul_pos pt pt))
    rw [show (x*x+y*y)*(t*t) = x*t*(x*t)+y*t*(y*t) by grind only,ex,ey,tsq]
    have := p.unit
    have := q.unit
    unfold dot
    grind only
  let m : Point := ⟨x,y,div_nn (nn_add p.hx q.hx) pt,div_nn (nn_add p.hy q.hy) pt,unit⟩
  have l : det p m * t = det p q := by
    change (p.x*y-p.y*x)*t = _
    rw [sub_mul,mul_assoc,mul_assoc,ex,ey]
    unfold det
    grind only
  have r : det m q * t = det p q := by
    change (x*q.y-y*q.x)*t = _
    rw [mul_comm x,mul_comm y,sub_mul,mul_assoc,mul_assoc,ex,ey]
    unfold det
    grind only
  have dl : dot p m * t = 1+dot p q := by
    change (p.x*x+p.y*y)*t = _
    rw [add_mul,mul_assoc,mul_assoc,ex,ey]
    have := p.unit
    unfold dot
    grind only
  have dr : dot m q * t = 1+dot p q := by
    change (x*q.x+y*q.y)*t = _
    rw [mul_comm x,mul_comm y,add_mul,mul_assoc,mul_assoc,ex,ey]
    have := q.unit
    unfold dot
    grind only
  have half : 2*dot p m = t := by
    apply cancel (ne_of_pos pt)
    rw [mul_assoc,dl,tsq]
  refine ⟨m,mul_pos_nonneg pt (by rw [l];exact ord),mul_pos_nonneg pt (by rw [r];exact ord),
    cancel (ne_of_pos pt) (dl.trans dr.symm),?_⟩
  rw [← mul_assoc,half,mul_comm,dl]

end
end Ecma262.ValueDomain.Real.Circle
