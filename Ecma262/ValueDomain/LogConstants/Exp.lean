module

public import Ecma262.ValueDomain.LogConstants.Certified

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.ValueDomain.Real

/-- Arbitrarily large logarithms arise by repeatedly multiplying by two. -/
theorem ln_above (y : Real) : ∃ x : Real, ∃ p : 0 < x, y < ln x p := by
  have p := LogConstants.two
  have q := ln_positive p base_two
  obtain ⟨z,h⟩ := archimedean y q
  let n := z.toNat
  have existsPow (k : Nat) : ∃ t : Real, ∃ pt : 0 < t,
      ln t pt = multiple k (ln (ofInt 2) p) := by
    induction k with
    | zero => exact ⟨1,zero_lt_one,by rw [ln_one,Int.natCast_zero,multiple_zero]⟩
    | succ k ih =>
      obtain ⟨a,pa,e⟩ := ih
      exact ⟨a*ofInt 2,mul_pos pa p,by
        rw [ln_product pa p,e,Int.natCast_succ,multiple_add,multiple_one]⟩
  obtain ⟨x,px,e⟩ := existsPow n
  refine ⟨x,px,?_⟩
  rw [e]
  exact lt_of_lt_of_le h (multiple_le (.inl q) (by unfold n; omega))

theorem ln_below (y : Real) : ∃ x : Real, ∃ p : 0 < x, ln x p < y := by
  obtain ⟨a,pa,gt⟩ := ln_above (-y)
  refine ⟨_,positive_ratio zero_lt_one pa,?_⟩
  rw [ln_quotient zero_lt_one pa,ln_one,sub_eq_add_neg,zero_add]
  simpa only [neg_neg] using (neg_lt _ _).mpr gt

theorem ln_lt {a b : Real} (pa : 0 < a) (pb : 0 < b) : ln a pa < ln b pb ↔ a < b := by
  constructor
  · intro h
    rcases trichotomy a b with l|rfl|g
    · exact l
    · exact False.elim (lt_irrefl _ h)
    · exact False.elim (lt_irrefl _ (lt_trans h (ln_increasing pb pa g)))
  exact ln_increasing pa pb

theorem ln_injective {a b : Real} (pa : 0 < a) (pb : 0 < b)
    (e : ln a pa = ln b pb) : a = b := by
  rcases trichotomy a b with l|h|g
  · exact False.elim ((lt_iff_not_le ..).mp (ln_increasing pa pb l) (.inr e.symm))
  · exact h
  · exact False.elim ((lt_iff_not_le ..).mp (ln_increasing pb pa g) (.inr e))

/-- Arbitrarily small positive changes in log space can be realized
by factors strictly greater than one. -/
private theorem factor {d : Real} (hd : 0 < d) :
    ∃ f : Real, ∃ p : 0 < f, 1 < f ∧ ln f p < d := by
  obtain ⟨t,pt,gt⟩ := small 1 d hd
  rw [mul_one] at gt
  have h : 1 < t+1 := by simpa only [zero_add] using (add_lt_add_iff _ _ 1).mpr pt
  have p := lt_trans zero_lt_one h
  refine ⟨_,p,h,lt_of_le_of_lt (ln_bounds p).2 ?_⟩
  rw [sub_eq_add_neg,add_assoc,add_neg,add_zero]
  exact gt

/-- Every real y is the natural logarithm of exactly one positive real.
Take the supremum of positive reals whose log is at most y and use
multiplicative factors on either side of the proposed inverse. -/
theorem exp_exists (y : Real) : ∃ x : Real, ∃ p : 0 < x, ln x p = y := by
  let P (x : Real) := ∃ p : 0 < x, ln x p ≤ y
  obtain ⟨a,pa,l⟩ := ln_below y
  obtain ⟨b,pb,h⟩ := ln_above y
  have mem : P a := ⟨pa,.inl l⟩
  have bound (x) (m : P x) : x ≤ b := by
    obtain ⟨p,le⟩ := m
    exact .inl ((ln_lt p pb).mp (lt_of_le_of_lt le h))
  obtain ⟨x,up,least⟩ := complete P ⟨_,mem⟩ ⟨_,bound⟩
  have p := lt_of_lt_of_le pa (up a mem)
  refine ⟨x,p,?_⟩
  rcases trichotomy (ln x p) y with lt|e|gt
  · have gap : 0 < y-ln x p := by rw [lt_sub_iff,zero_add]; exact lt
    obtain ⟨f,pf,hf,small⟩ := factor gap
    rw [lt_sub_iff] at small
    have m : P (f*x) := ⟨mul_pos pf p,.inl (by rw [ln_product pf p];exact small)⟩
    have larger := mul_lt_mul_pos hf p
    rw [one_mul] at larger
    exact False.elim ((lt_iff_not_le ..).mp larger (up _ m))
  · exact e
  have gap : 0 < ln x p-y := by rw [lt_sub_iff,zero_add]; exact gt
  obtain ⟨f,pf,hf,small⟩ := factor gap
  rw [lt_sub_iff,add_comm,← lt_sub_iff] at small
  let z := divide x f (ne_of_pos pf)
  have pz := positive_ratio p pf
  have high : y < ln z pz := by rw [ln_quotient p pf]; exact small
  have zBound (w) (m : P w) : w ≤ z := by
    obtain ⟨pw,le⟩ := m
    exact .inl ((ln_lt pw pz).mp (lt_of_le_of_lt le high))
  have low : z < x := by
    rw [← mul_lt_iff pf,show z*f = x from divide_mul ..,mul_comm x f]
    simpa only [one_mul] using mul_lt_mul_pos hf p
  exact False.elim ((lt_iff_not_le ..).mp low (least z zBound))

noncomputable def exp (x : Real) : Real := (exp_exists x).choose

theorem exp_positive (x : Real) : 0 < exp x := (exp_exists x).choose_spec.choose

theorem ln_exp (x : Real) : ln (exp x) (exp_positive x) = x := (exp_exists x).choose_spec.choose_spec

theorem exp_ln (x : Real) (p : 0 < x) : exp (ln x p) = x :=
  ln_injective (exp_positive _) p (ln_exp _)

theorem exp_add (x y : Real) : exp (x+y) = exp x * exp y := by
  apply ln_injective (exp_positive _) (mul_pos (exp_positive _) (exp_positive _))
  rw [ln_exp,ln_product (exp_positive x) (exp_positive y),ln_exp,ln_exp]

theorem exp_zero : exp 0 = 1 :=
  ln_injective (exp_positive 0) zero_lt_one ((ln_exp _).trans ln_one.symm)

noncomputable def e := exp 1

theorem e_positive : 0 < e := exp_positive 1
theorem ln_e : ln e e_positive = 1 := ln_exp 1

theorem e_unique {x : Real} (p : 0 < x) (h : ln x p = 1) : x = e :=
  ln_injective p e_positive (h.trans ln_e.symm)

end Ecma262.ValueDomain.Real
