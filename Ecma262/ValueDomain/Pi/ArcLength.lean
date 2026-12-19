module

public import Ecma262.ValueDomain.Pi.Circle

@[expose] public section

namespace Ecma262.ValueDomain.Real.Circle
open scoped Algebra
noncomputable section

structure Plane where
  x : Real
  y : Real

def dist (a b : Plane) :=
  sqrt ((a.x-b.x)*(a.x-b.x) + (a.y-b.y)*(a.y-b.y)) (nn_add (nn_sq _) (nn_sq _))

theorem dist_nn (a b : Plane) : 0 ≤ dist a b := sqrt_nonneg ..

theorem dist_sq (a b : Plane) :
    dist a b * dist a b = (a.x-b.x)*(a.x-b.x) + (a.y-b.y)*(a.y-b.y) := sqrt_sq ..

theorem dist_refl (a : Plane) : dist a a = 0 := by
  apply (sq_eq_sq_iff (dist_nn ..) (le_refl _)).mp
  simp only [dist_sq,sub_self,zero_mul,zero_add]

theorem dist_triangle (p q r : Plane) : dist p r ≤ dist p q + dist q r := by
  apply sq_le (nn_add (dist_nn ..) (dist_nn ..))
  have h := cauchy _ _ _ _ _ _ (dist_nn p q) (dist_nn q r) (dist_sq p q) (dist_sq q r)
  rw [show ∀ x y : Real, (x+y)*(x+y) = x*x+y*y+2*(x*y) by intros; grind only,
    dist_sq,dist_sq,dist_sq]
  grind only

/-- A parametrized curve with endpoints. We need no a priori
regularity assumptions to define its polygonal lengths. -/
structure Curve (α : Type) where
  place : α → Plane
  order : α → α → Prop
  first : α
  last : α
  initial : ∀ t, order first t
  final : ∀ t, order t last

namespace Curve
variable {α β : Type}

inductive Path (f : Curve α) : α → α → Real → Prop
  | single {p q} (ord : f.order p q) : Path f p q (dist (f.place p) (f.place q))
  | cons {p q r s} (ord : f.order p q) (tail : Path f q r s) :
      Path f p r (dist (f.place p) (f.place q)+s)

/-- Arc length as the least upper bound over arbitrary finite partitions. -/
def Length (f : Curve α) (v : Real) :=
  (∀ s, f.Path f.first f.last s → s ≤ v) ∧
  (∀ u, (∀ s, f.Path f.first f.last s → s ≤ u) → v ≤ u)

theorem Length.unique {f : Curve α} {a b} (h : f.Length a) (g : f.Length b) : a = b :=
  le_antisymm (h.2 b g.1) (g.2 a h.1)

theorem Path.append {f : Curve α} {p q r x y} (a : f.Path p q x) (b : f.Path q r y) :
    f.Path p r (x+y) := by
  induction a with
  | single e => exact .cons e b
  | cons e _ ih => rw [add_assoc]; exact .cons e (ih b)

def concat (f : Curve α) (g : Curve β) : Curve (α ⊕ β) where
  place := Sum.elim f.place g.place
  order a b := match a,b with
    | .inl x,.inl y => f.order x y
    | .inl _,.inr _ => True
    | .inr x,.inr y => g.order x y
    | .inr _,.inl _ => False
  first := .inl f.first
  last := .inr g.last
  initial t := by cases t with
                  | inl t => exact f.initial t
                  | inr _ => trivial
  final t := by cases t with
                | inr t => exact g.final t
                | inl _ => trivial

variable {f : Curve α} {g : Curve β}

theorem Path.left {p q x} (h : f.Path p q x) (g : Curve β) :
    (f.concat g).Path (.inl p) (.inl q) x := by
  induction h with
  | single e => exact .single e
  | @cons p q r s e _ ih => exact Path.cons (f := f.concat g) (p := .inl p) (q := .inl q) (r := .inl r) (s := s) e ih

theorem Path.right (f : Curve α) {p q x} (h : g.Path p q x) :
    (f.concat g).Path (.inr p) (.inr q) x := by
  induction h with
  | single e => exact .single e
  | @cons p q r s e _ ih => exact Path.cons (f := f.concat g) (p := .inr p) (q := .inr q) (r := .inr r) (s := s) e ih

theorem Path.cross (eq : f.place f.last = g.place g.first) {p q x y}
    (l : f.Path p f.last x) (r : g.Path g.first q y) :
    (f.concat g).Path (.inl p) (.inr q) (x+y) := by
  apply (l.left g).append
  have h : (f.concat g).Path (.inl f.last) (.inr g.first) 0 := by
    have d : dist (f.place f.last) (g.place g.first) = 0 := by rw [eq,dist_refl]
    rw [← d]
    exact .single trivial
  simpa only [zero_add] using h.append (r.right f)

/-- A partition can skip the junction between two curves. Inserting
the missing junction never decreases the polygonal length. -/
theorem Path.split (eq : f.place f.last = g.place g.first) {i j s}
    (h : (f.concat g).Path i j s) :
    match i,j with
    | .inl p,.inl q => f.Path p q s
    | .inr p,.inr q => g.Path p q s
    | .inl p,.inr q => ∃ l r, f.Path p f.last l ∧ g.Path g.first q r ∧ s ≤ l+r
    | .inr _,.inl _ => False := by
  have split (p q) : dist (f.place p) (g.place q) ≤
      dist (f.place p) (f.place f.last) + dist (g.place g.first) (g.place q) := by
    rw [eq]; exact dist_triangle ..
  induction h with
  | @single p q ord =>
    cases p <;> cases q
    · exact .single ord
    · exact ⟨_,_,.single (f.final _),.single (g.initial _),split ..⟩
    · exact ord
    exact .single ord
  | @cons p q r s ord tail ih =>
    cases p <;> cases q <;> cases r
    · exact .cons ord ih
    · obtain ⟨a,b,l,u,e⟩ := ih
      refine ⟨_,_,.cons ord l,u,?_⟩
      rw [add_assoc]; exact add_le_add (le_refl _) e
    · exact False.elim ih
    · refine ⟨_,_,.single (f.final _),.cons (g.initial _) ih,?_⟩
      rw [← add_assoc]; exact add_le_add (split ..) (le_refl _)
    · exact False.elim ord
    · exact False.elim ord
    · exact False.elim ih
    exact .cons ord ih

theorem Length.concat {x y} (l : f.Length x) (r : g.Length y)
    (eq : f.place f.last = g.place g.first) : (f.concat g).Length (x+y) := by
  constructor
  · intro s h
    obtain ⟨a,b,p,q,e⟩ := h.split eq
    exact le_trans e (add_le_add (l.1 _ p) (r.1 _ q))
  intro u b
  rw [← le_sub_iff]
  apply l.2
  intro a p
  rw [le_sub_iff,add_comm,← le_sub_iff]
  apply r.2
  intro d q
  rw [le_sub_iff,add_comm]
  exact b _ (Path.cross eq p q)

end Curve
end
end Ecma262.ValueDomain.Real.Circle
