module

public import Ecma262.ValueDomain.Logarithm

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.ValueDomain.Real

theorem sq_lt_sq {a b : Real} (p : 0 ≤ a) (lt : a < b) : a*a < b*b := by
  have q := lt_of_le_of_lt p lt
  exact lt_of_le_of_lt (mul_le_mul_left_nonneg p (.inl lt)) (mul_lt_mul_pos lt q)

theorem sq_lt_sq_iff {a b : Real} (p : 0 ≤ a) (q : 0 ≤ b) : a*a < b*b ↔ a < b := by
  constructor
  · intro h
    rw [lt_iff_not_le]
    intro ba
    exact (lt_iff_not_le ..).mp h (le_trans (mul_le_mul_left_nonneg q ba)
      (mul_le_mul_nonneg ba p))
  exact sq_lt_sq p

theorem sq_eq_sq_iff {a b : Real} (p : 0 ≤ a) (q : 0 ≤ b) : a*a = b*b ↔ a = b := by
  constructor
  · intro h
    rcases trichotomy a b with lt|e|gt
    · exact False.elim ((lt_iff_not_le ..).mp (sq_lt_sq p lt) (.inr h.symm))
    · exact e
    · exact False.elim ((lt_iff_not_le ..).mp (sq_lt_sq q gt) (.inr h))
  rintro rfl; rfl

theorem sq_sub_sq (a b : Real) : a*a - b*b = (a-b)*(a+b) := by
  rw [sub_mul,mul_add,mul_add,mul_comm b a, add_comm (a*b) (b*b)]
  have aux (x y z : Real) : x+z - (y+z) = x-y := by
    have e : x+z - (y+z) + (y+z) = x-y + (y+z) := by
      rw [sub_add_cancel,← add_assoc,sub_add_cancel]
    simpa only [add_assoc,add_neg,add_zero] using congrArg (· + -(y+z)) e
  rw [aux]

theorem bounded_small {u v bound : Real} (hu : 0 ≤ u) (hv : 0 < v) (hb : 0 < bound) :
    ∃ t, 0 < t ∧ t ≤ bound ∧ t*u < v := by
  obtain ⟨t,pt,lt⟩ := small u v hv
  rcases trichotomy t bound with l|e|g
  · exact ⟨t,pt,.inl l,lt⟩
  · exact ⟨t,pt,.inr e,lt⟩
  exact ⟨bound,hb,le_refl _,lt_of_le_of_lt (mul_le_mul_nonneg (.inl g) hu) lt⟩

private theorem bump_up {a x : Real} (pa : 0 ≤ a) (lt : a*a < x) :
    ∃ b, a < b ∧ b*b < x := by
  have z : 0 ≤ a+a := by simpa only [zero_add] using add_le_add pa pa
  have p : 0 ≤ a+a+1 := by simpa only [zero_add] using add_le_add z (.inl zero_lt_one)
  have gap : 0 < x - a*a := by rw [lt_sub_iff,zero_add]; exact lt
  obtain ⟨t,pt,one,hi⟩ := bounded_small p gap zero_lt_one
  refine ⟨a+t,?_,?_⟩
  · rw [add_comm]; simpa only [zero_add] using (add_lt_add_iff _ _ a).mpr pt
  have inc : (a+t)*(a+t)-a*a ≤ t*(a+a+1) := by
    rw [sq_sub_sq,add_comm a t,sub_eq_add_neg,add_assoc,add_neg,add_zero,
      add_assoc t,add_comm t]
    exact mul_le_mul_left_nonneg (.inl pt) ((add_le_add_left ..).mpr one)
  have h := lt_of_le_of_lt inc hi
  rwa [sub_eq_add_neg,sub_eq_add_neg,add_lt_add_iff] at h

private theorem bump_down {a x : Real} (px : 0 ≤ x) (pa : 0 ≤ a) (lt : x < a*a) :
    ∃ b, 0 ≤ b ∧ b < a ∧ x < b*b := by
  have pos : 0 < a := (sq_lt_sq_iff (le_refl 0) pa).mp (by
    rw [zero_mul];exact lt_of_le_of_lt px lt)
  have z : 0 ≤ a+a := by simpa only [zero_add] using add_le_add pa pa
  have gap : 0 < a*a-x := by rw [lt_sub_iff,zero_add]; exact lt
  obtain ⟨t,pt,le,hi⟩ := bounded_small z gap pos
  have low : 0 ≤ a-t := by rw [le_sub_iff,zero_add]; exact le
  have upper : a-t < a := by
    rw [sub_lt_iff,add_comm]; simpa only [zero_add] using (add_lt_add_iff _ _ a).mpr pt
  refine ⟨a-t,low,upper,?_⟩
  have inc : a*a - (a-t)*(a-t) ≤ t*(a+a) := by
    rw [sq_sub_sq,sub_sub]
    exact mul_le_mul_left_nonneg (.inl pt) ((add_le_add_left ..).mpr (.inl upper))
  have h := lt_of_le_of_lt inc hi
  rw [sub_eq_add_neg (a*a),sub_eq_add_neg (a*a) x,add_comm (a*a),add_comm (a*a),add_lt_add_iff,neg_lt] at h
  exact h

/-- The positive square root exists by completeness. The least upper
bound cannot have a smaller square, since it could then be increased,
or a greater square, since a smaller upper bound would suffice. -/
theorem sqrt_exists (x : Real) (p : 0 ≤ x) : ∃ z, 0 ≤ z ∧ z*z = x := by
  let P (a : Real) := 0 ≤ a ∧ a*a ≤ x
  have zero : P 0 := ⟨le_refl _,by rw [zero_mul]; exact p⟩
  have high (a) (h : P a) : a ≤ x+1 := by
    rcases trichotomy a 1 with lt|eq|gt
    · have one : 1 ≤ x+1 := by simpa only [zero_add] using add_le_add p (le_refl 1)
      exact le_trans (.inl lt) one
    · rw [eq]; simpa only [zero_add] using add_le_add p (le_refl 1)
    · have below := mul_le_mul_nonneg (.inl gt) h.1
      rw [one_mul] at below
      have incr : x ≤ x+1 := by rw [add_comm]; simpa only [zero_add] using add_le_add (.inl zero_lt_one) (le_refl x)
      exact le_trans below (le_trans h.2 incr)
  obtain ⟨a,upper,least⟩ := complete P ⟨0,zero⟩ ⟨x+1,high⟩
  have pa := upper 0 zero
  refine ⟨a,pa,?_⟩
  rcases trichotomy (a*a) x with lt|eq|gt
  · obtain ⟨b,ab,lo⟩ := bump_up pa lt
    exact False.elim ((lt_iff_not_le ..).mp ab (upper b ⟨le_trans pa (.inl ab),.inl lo⟩))
  · exact eq
  obtain ⟨b,pb,ba,sq⟩ := bump_down p pa gt
  have up (c) (h : P c) : c ≤ b := .inl ((sq_lt_sq_iff h.1 pb).mp (lt_of_le_of_lt h.2 sq))
  exact False.elim ((lt_iff_not_le ..).mp ba (least b up))

noncomputable def sqrt (x : Real) (p : 0 ≤ x) := (sqrt_exists x p).choose

theorem sqrt_nonneg (x : Real) (p : 0 ≤ x) : 0 ≤ x.sqrt p :=
  (sqrt_exists x p).choose_spec.1

theorem sqrt_sq (x : Real) (p : 0 ≤ x) : x.sqrt p * x.sqrt p = x :=
  (sqrt_exists x p).choose_spec.2

theorem sqrt_unique {x y : Real} (p : 0 ≤ x) (q : 0 ≤ y) (eq : y*y = x) :
    x.sqrt p = y := (sq_eq_sq_iff (sqrt_nonneg x p) q).mp ((sqrt_sq ..).trans eq.symm)

end Ecma262.ValueDomain.Real
