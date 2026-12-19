module

public import Ecma262.ValueDomain.Extended

@[expose] public section

namespace Ecma262.ValueDomain.Real

theorem ne_of_pos {x : Real} (p : 0 < x) : x ≠ 0 := fun e =>
  lt_irrefl _ (e ▸ p)

theorem lt_of_lt_of_le {a b c : Real} (ab : a < b) (bc : b ≤ c) : a < c := by
  rcases bc with h|rfl
  · exact lt_trans ab h
  exact ab

theorem lt_of_le_of_lt {a b c : Real} (ab : a ≤ b) (bc : b < c) : a < c := by
  rcases ab with h|rfl
  · exact lt_trans h bc
  exact bc

theorem add_le_add_left (x y z : Real) : z+x ≤ z+y ↔ x ≤ y := by
  rw [add_comm z,add_comm z,add_le_add_iff]

theorem sub_chain (a b c : Real) : (c-b) + (b-a) = c-a := by
  rw [sub_eq_add_neg b,← add_assoc,sub_add_cancel,sub_eq_add_neg]

theorem mul_pos_nonneg {a b : Real} (p : 0 < b) (h : 0 ≤ a*b) : 0 ≤ a := by
  rwa [← mul_le_iff p,zero_mul]

theorem mul_le_mul_left_nonneg {x y z : Real} (p : 0 ≤ z) (h : x ≤ y) : z*x ≤ z*y := by
  rw [mul_comm z,mul_comm z]
  exact mul_le_mul_nonneg h p

namespace Logarithm

/-- For 0 < a ≤ b, (b-a)/b is the lower Darboux sum of 1/t on
the single subinterval [a,b]. The proof argument keeps division finite. -/
noncomputable def strip (a b : Real) (pb : 0 < b) := divide (b-a) b (ne_of_pos pb)

theorem strip_mul (a b : Real) (pb : 0 < b) : strip a b pb * b = b-a := divide_mul ..

theorem strip_nonneg {a b : Real} (pb : 0 < b) (ab : a ≤ b) : 0 ≤ strip a b pb := by
  apply mul_pos_nonneg pb
  rw [strip_mul,le_sub_iff,zero_add]; exact ab

/-- Arbitrary finite partitions, with a genuine right-endpoint
rectangle on each subinterval. Repeated endpoints contribute zero. -/
inductive Sum : Real → Real → Real → Prop
  | empty {a : Real} (pa : 0 < a) : Sum a a 0
  | cons {a c b u : Real} (pa : 0 < a) (ac : a ≤ c) (pc : 0 < c)
      (tail : Sum c b u) : Sum a b (strip a c pc + u)

theorem Sum.single {a b : Real} (pa : 0 < a) (ab : a ≤ b) :
    Sum a b (strip a b (lt_of_lt_of_le pa ab)) := by
  simpa only [add_zero] using Sum.cons pa ab (lt_of_lt_of_le pa ab)
    (Sum.empty (lt_of_lt_of_le pa ab))

theorem Sum.bounds {a b s : Real} (h : Sum a b s) :
    0 < a ∧ a ≤ b ∧ 0 ≤ s ∧ s*a ≤ b-a := by
  induction h with
  | empty p => exact ⟨p,le_refl _,le_refl _,by rw [zero_mul,sub_self]; exact le_refl _⟩
  | @cons a c b u pa ac pc _ ih =>
    obtain ⟨_,cb,pu,high⟩ := ih
    have p := strip_nonneg pc ac
    refine ⟨pa,le_trans ac cb,by simpa only [zero_add] using add_le_add p pu,?_⟩
    have l := mul_le_mul_left_nonneg p ac
    have r := le_trans (mul_le_mul_left_nonneg pu ac) high
    rw [strip_mul] at l
    rw [add_mul,add_comm,← sub_chain a c b]
    exact add_le_add r l

theorem Sum.append {a c b s u : Real} (h : Sum a c s) (g : Sum c b u) :
    Sum a b (s+u) := by
  induction h with
  | empty => rw [zero_add]; exact g
  | cons p q r _ ih => rw [add_assoc]; exact .cons p q r (ih g)

theorem strip_split {a c b : Real} (ac : a ≤ c) (cb : c ≤ b) (pc : 0 < c) (pb : 0 < b) :
    strip a b pb ≤ strip a c pc + strip c b pb := by
  have h := mul_le_mul_left_nonneg (strip_nonneg pc ac) cb
  rw [strip_mul] at h
  rw [← mul_le_iff pb,strip_mul,add_mul,strip_mul,add_comm,← sub_chain a c b]
  exact add_le_add (le_refl _) h

/-- Inserting any extra endpoint cannot decrease a lower sum. -/
theorem Sum.split {a b c s : Real} (h : Sum a b s) (ac : a ≤ c) (cb : c ≤ b) :
    ∃ l r, Sum a c l ∧ Sum c b r ∧ s ≤ l+r := by
  induction h with
  | empty p =>
    obtain rfl := le_antisymm ac cb
    exact ⟨0,0,.empty p,.empty p,by rw [zero_add];exact le_refl _⟩
  | @cons a d b u pa ad pd tail ih =>
    have pc := lt_of_lt_of_le pa ac
    rcases trichotomy c d with cd|rfl|dc
    · refine ⟨_,_,Sum.single pa ac, .cons pc (.inl cd) pd tail,?_⟩
      rw [← add_assoc]
      exact add_le_add (strip_split ac (.inl cd) pc pd) (le_refl _)
    · exact ⟨_,_,Sum.single pa ad,tail,le_refl _⟩
    obtain ⟨l,r,p,q,e⟩ := ih (.inl dc) cb
    exact ⟨_,r,.cons pa ad pd p,q,by rw [add_assoc]; exact add_le_add (le_refl _) e⟩

theorem Sum.rescale {a b s : Real} (h : Sum a b s) {d : Real} (pd : 0 < d) :
    Sum (a*d) (b*d) s := by
  induction h with
  | empty p => exact .empty (mul_pos p pd)
  | @cons a c b u pa ac pc _ ih =>
    have e : strip a c pc = strip (a*d) (c*d) (mul_pos pc pd) := by
      apply cancel (ne_of_pos (mul_pos pc pd))
      rw [strip_mul,← mul_assoc,strip_mul,sub_mul]
    rw [e]
    exact .cons (mul_pos pa pd) (mul_le_mul_nonneg ac (.inl pd)) (mul_pos pc pd) ih

theorem exists_area {a b : Real} (pa : 0 < a) (ab : a ≤ b) :
    ∃ v, (∀ s, Sum a b s → s ≤ v) ∧ (∀ u, (∀ s, Sum a b s → s ≤ u) → v ≤ u) := by
  apply complete _ ⟨_,Sum.single pa ab⟩
  refine ⟨divide (b-a) a (ne_of_pos pa),?_⟩
  intro s h
  rw [← mul_le_iff pa,divide_mul]
  exact h.bounds.2.2.2

/-- The integral of 1/t on the positive interval [a,b], as a supremum
over all finite lower Darboux sums. -/
noncomputable def area (a b : Real) (pa : 0 < a) (ab : a ≤ b) :=
  (exists_area pa ab).choose

theorem area_high {a b s : Real} (pa : 0 < a) (ab : a ≤ b) (h : Sum a b s) :
    s ≤ area a b pa ab := (exists_area pa ab).choose_spec.1 _ h

theorem area_le {a b u : Real} (pa : 0 < a) (ab : a ≤ b) (h : ∀ s, Sum a b s → s ≤ u) :
    area a b pa ab ≤ u := (exists_area pa ab).choose_spec.2 u h


theorem area_add {a c b : Real} (pa : 0 < a) (ac : a ≤ c) (cb : c ≤ b) :
    area a b pa (le_trans ac cb) =
      area a c pa ac + area c b (lt_of_lt_of_le pa ac) cb := by
  apply le_antisymm
  · apply area_le
    intro s h
    obtain ⟨l,r,p,q,e⟩ := h.split ac cb
    exact le_trans e (add_le_add (area_high _ _ p) (area_high _ _ q))
  rw [← le_sub_iff]
  apply area_le
  intro l p
  rw [le_sub_iff,add_comm,← le_sub_iff]
  apply area_le
  intro r q
  rw [le_sub_iff,add_comm]
  exact area_high _ _ (p.append q)

theorem area_self {a : Real} (p : 0 < a) : area a a p (le_refl a) = 0 := by
  apply le_antisymm
  · apply area_le
    intro s h
    have l := h.bounds.2.2.2
    rw [sub_self] at l
    rwa [← mul_le_iff p,zero_mul]
  exact area_high _ _ (.empty p)

theorem area_rescale {a b d : Real} (pa : 0 < a) (ab : a ≤ b) (pd : 0 < d) :
    area (a*d) (b*d) (mul_pos pa pd) (mul_le_mul_nonneg ab (.inl pd)) = area a b pa ab := by
  apply le_antisymm
  · apply area_le
    intro s h
    let inv := divide 1 d (ne_of_pos pd)
    have one : inv*d = 1 := divide_mul ..
    have p : 0 < inv := by rw [← mul_lt_iff pd,one,zero_mul]; exact zero_lt_one
    have g := h.rescale p
    rw [mul_assoc,mul_assoc,mul_comm d inv,one,mul_one,mul_one] at g
    exact area_high _ _ g
  · apply area_le
    exact fun _ h => area_high _ _ (h.rescale pd)

theorem area_bounds {a b : Real} (pa : 0 < a) (ab : a ≤ b) :
    b-a ≤ area a b pa ab * b ∧ area a b pa ab * a ≤ b-a := by
  have p := lt_of_lt_of_le pa ab
  constructor
  · have h := mul_le_mul_nonneg (area_high pa ab (Sum.single pa ab)) (.inl p)
    rwa [strip_mul] at h
  rw [← divide_mul (b-a) a (ne_of_pos pa),mul_le_iff pa]
  apply area_le
  intro s h
  rw [← mul_le_iff pa,divide_mul]
  exact h.bounds.2.2.2

theorem area_pos {a b : Real} (pa : 0 < a) (ab : a < b) :
    0 < area a b pa (.inl ab) := by
  rw [← mul_lt_iff (lt_trans pa ab),zero_mul]
  apply lt_of_lt_of_le _ (area_bounds _ _).1
  rw [lt_sub_iff,zero_add]; exact ab

open Classical in
/-- Directed integral on arbitrary positive endpoints. -/
noncomputable def integral (a b : Real) (pa : 0 < a) (pb : 0 < b) :=
  if h : a < b then area a b pa (.inl h) else -area b a pb (Classical.byContradiction (fun e => h ((lt_iff_not_le ..).mpr e)))

theorem integral_forward {a b : Real} (pa : 0 < a) (pb : 0 < b) (ab : a ≤ b) :
    integral a b pa pb = area a b pa ab := by
  unfold integral
  split
  · rfl
  next h =>
    rcases ab with l|rfl
    · contradiction
    rw [area_self,neg_zero]

theorem integral_swap {a b : Real} (pa : 0 < a) (pb : 0 < b) :
    integral a b pa pb = -integral b a pb pa := by
  rcases trichotomy a b with l|rfl|g
  · have e : ¬ b < a := fun h => lt_irrefl _ (lt_trans h l)
    unfold integral
    rw [dite_eq_left l,dite_eq_right e,neg_neg]
  · rw [integral_forward pa pb (le_refl _),area_self,neg_zero]
  have e : ¬ a < b := fun h => lt_irrefl _ (lt_trans h g)
  unfold integral
  rw [dite_eq_right e,dite_eq_left g]

theorem integral_rescale {a b d : Real} (pa : 0 < a) (pb : 0 < b) (pd : 0 < d) :
    integral (a*d) (b*d) (mul_pos pa pd) (mul_pos pb pd) = integral a b pa pb := by
  have aux (x y : Real) (px : 0 < x) (py : 0 < y) (h : x ≤ y) :
      integral (x*d) (y*d) (mul_pos px pd) (mul_pos py pd) = integral x y px py := by
    rw [integral_forward _ _ (mul_le_mul_nonneg h (.inl pd)),integral_forward _ _ h,area_rescale px h pd]
  rcases trichotomy a b with l|rfl|g
  · exact aux _ _ pa pb (.inl l)
  · exact aux _ _ pa pb (le_refl _)
  rw [integral_swap,integral_swap pa pb,aux _ _ pb pa (.inl g)]


theorem integral_base {u a b : Real} (pu : 0 < u) (pa : 0 < a) (pb : 0 < b)
    (ua : u ≤ a) (ub : u ≤ b) :
    integral a b pa pb = area u b pu ub - area u a pu ua := by
  have aux (x y : Real) (px : 0 < x) (py : 0 < y) (ux : u ≤ x) (uy : u ≤ y) (h : x ≤ y) :
      integral x y px py + area u x pu ux = area u y pu uy := by
    rw [integral_forward px py h,add_comm]
    exact (area_add pu ux h).symm
  have e : integral a b pa pb + area u a pu ua = area u b pu ub := by
    rcases trichotomy a b with l|rfl|g
    · exact aux _ _ pa pb ua ub (.inl l)
    · exact aux _ _ pa pb ua ub (le_refl _)
    rw [integral_swap,← aux _ _ pb pa ub ua (.inl g),← add_assoc,neg_add,zero_add]
  rw [← e,sub_eq_add_neg,add_assoc,add_neg,add_zero]

theorem integral_add {a b c : Real} (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) :
    integral a c pa pc = integral a b pa pb + integral b c pb pc := by
  have common (x y : Real) (p : 0 < x) (q : 0 < y) :
      ∃ u, 0 < u ∧ u ≤ x ∧ u ≤ y := by
    rcases trichotomy x y with l|rfl|g
    · exact ⟨x,p,le_refl _,.inl l⟩
    · exact ⟨x,p,le_refl _,le_refl _⟩
    exact ⟨y,q,.inl g,le_refl _⟩
  obtain ⟨v,pv,va,vb⟩ := common a b pa pb
  obtain ⟨u,pu,uv,uc⟩ := common v c pv pc
  have ua := le_trans uv va
  have ub := le_trans uv vb
  rw [integral_base pu pa pc ua uc,integral_base pu pa pb ua ub,integral_base pu pb pc ub uc,
      add_comm,sub_chain]

end Logarithm

open Logarithm

/-- Natural logarithm on its positive real domain, by integration of 1/t. -/
noncomputable def ln (x : Real) (p : 0 < x) := integral 1 x zero_lt_one p

theorem ln_one : ln 1 zero_lt_one = 0 := by
  rw [ln,integral_forward _ _ (le_refl _),area_self]

theorem ln_increasing {x y : Real} (p : 0 < x) (q : 0 < y) (h : x < y) :
    ln x p < ln y q := by
  rw [ln,ln,integral_add zero_lt_one p q,integral_forward p q (.inl h),add_comm]
  simpa only [zero_add] using
    (add_lt_add_iff _ _ (integral 1 x zero_lt_one p)).mpr (area_pos p h)

theorem ln_positive {x : Real} (p : 0 < x) (gt : 1 < x) : 0 < ln x p := by
  simpa only [ln_one] using ln_increasing zero_lt_one p gt

theorem ln_product {x y : Real} (p : 0 < x) (q : 0 < y) :
    ln (x*y) (mul_pos p q) = ln x p + ln y q := by
  have e := integral_rescale zero_lt_one p q
  simp only [one_mul] at e
  rw [ln,ln,ln,integral_add zero_lt_one q (mul_pos p q),e,add_comm]

theorem ln_bounds {x : Real} (p : 0 < x) : x - 1 ≤ ln x p * x ∧ ln x p ≤ x - 1 := by
  rcases trichotomy 1 x with l|rfl|g
  · rw [ln,integral_forward _ _ (.inl l)]
    simpa only [mul_one] using area_bounds zero_lt_one (.inl l)
  · rw [ln_one,zero_mul,sub_self]; exact ⟨le_refl _,le_refl _⟩
  have h := area_bounds p (.inl g)
  have e : x - 1 = -(1 - x) := by
    have s := sub_chain x 1 x
    rw [sub_self] at s
    calc _ = x - 1 + ((1-x) + -(1-x)) := by simp
         _ = _ := by rw [← add_assoc,s,zero_add]
  rw [ln,integral_swap,integral_forward _ _ (.inl g),e,neg_mul,neg_le,neg_le]
  simpa only [mul_one,and_comm] using h


theorem positive_ratio {x y : Real} (p : 0 < x) (q : 0 < y) :
    0 < divide x y (ne_of_pos q) := by
  rw [← mul_lt_iff q,zero_mul,divide_mul]
  exact p

theorem ln_quotient {x y : Real} (p : 0 < x) (q : 0 < y) :
    ln (divide x y (ne_of_pos q)) (positive_ratio p q) = ln x p - ln y q := by
  have h := ln_product (positive_ratio p q) q
  have eq (a b : Real) (pa : 0 < a) (pb : 0 < b) (e : a = b) : ln a pa = ln b pb := by
    subst b; rfl
  have e := eq _ _ (mul_pos (positive_ratio p q) q) p (divide_mul ..)
  rw [h] at e
  rw [← e,sub_eq_add_neg,add_assoc,add_neg,add_zero]

/-- Logarithms with a base greater than one, including the two bases
used in the mathematical operations clause. -/
noncomputable def logBase (b x : Real) (h : 1 < b) (p : 0 < x) :=
  divide (ln x p) (ln b (lt_trans zero_lt_one h)) (ne_of_pos (ln_positive _ h))

theorem base_two : 1 < ofInt 2 := (ofInt_lt 1 2).mpr (by decide)
theorem base_ten : 1 < ofInt 10 := (ofInt_lt 1 10).mpr (by decide)

noncomputable def log2 (x : Real) (p : 0 < x) := logBase (ofInt 2) x base_two p
noncomputable def log10 (x : Real) (p : 0 < x) := logBase (ofInt 10) x base_ten p

theorem logBase_mul_ln {b x : Real} (h : 1 < b) (p : 0 < x) :
    logBase b x h p * ln b (lt_trans zero_lt_one h) = ln x p := divide_mul ..

theorem logBase_product {b x y : Real} (h : 1 < b) (p : 0 < x) (q : 0 < y) :
    logBase b (x*y) h (mul_pos p q) = logBase b x h p + logBase b y h q := by
  apply cancel (ne_of_pos (ln_positive (lt_trans zero_lt_one h) h))
  rw [logBase_mul_ln,ln_product p q,add_mul,logBase_mul_ln,logBase_mul_ln]

theorem logBase_self {b : Real} (h : 1 < b) :
    logBase b b h (lt_trans zero_lt_one h) = 1 :=
  divide_unique _ (one_mul _)

theorem logBase_one {b : Real} (h : 1 < b) : logBase b 1 h zero_lt_one = 0 := by
  apply cancel (ne_of_pos (ln_positive (lt_trans zero_lt_one h) h))
  rw [logBase_mul_ln,ln_one,zero_mul]

theorem logBase_increasing {b x y : Real} (h : 1 < b) (p : 0 < x) (q : 0 < y) (gt : x < y) :
    logBase b x h p < logBase b y h q := by
  rw [← mul_lt_iff (ln_positive (lt_trans zero_lt_one h) h),logBase_mul_ln,logBase_mul_ln]
  exact ln_increasing p q gt

theorem logBase_power (b : Int) (h : 1 < b) (n : Nat) :
    logBase (ofInt b) (ofInt (b^n)) ((ofInt_lt ..).mpr h)
      ((ofInt_lt 0 _).mpr (Int.pow_pos (by omega))) = ofInt n := by
  have hb : 1 < ofInt b := (ofInt_lt ..).mpr h
  have pos : 0 < ofInt b := lt_trans zero_lt_one hb
  induction n with
  | zero =>
    have eq : ofInt (b^0) = 1 := by rw [Int.pow_zero]; rfl
    have aux (z : Real) (hz : 0 < z) (e : z = 1) : logBase (ofInt b) z hb hz = 0 := by
      subst z; exact logBase_one hb
    exact aux _ _ eq
  | succ n ih =>
    have pn : 0 < ofInt (b^n) := (ofInt_lt 0 _).mpr (Int.pow_pos (by omega))
    have eq : ofInt (b^(n+1)) = ofInt (b^n)*ofInt b := by rw [ofInt_product,Int.pow_succ]
    have aux (z : Real) (hz : 0 < z) (e : z = ofInt (b^n)*ofInt b) :
        logBase (ofInt b) z hb hz = ofInt (↑(n+1 : Nat)) := by
      subst z
      rw [logBase_product hb pn pos,logBase_self,ih,Int.natCast_add,ofInt_add]
      rfl
    exact aux _ _ eq



/-- Exact normalization of the logarithm on every positive pair.
The interval between the two endpoint rectangles has quadratic
width near x = y. -/
theorem ln_difference_bounds {x y : Real} (p : 0 < x) (q : 0 < y) :
    x-y ≤ (ln x p - ln y q)*x ∧ (ln x p - ln y q)*y ≤ x-y := by
  have h := ln_bounds (positive_ratio p q)
  rw [ln_quotient p q] at h
  have lo := mul_le_mul_nonneg h.1 (.inl q)
  have hi := mul_le_mul_nonneg h.2 (.inl q)
  rw [sub_mul,divide_mul,one_mul,mul_assoc,divide_mul] at lo
  rw [sub_mul _ 1,divide_mul,one_mul] at hi
  exact ⟨lo,hi⟩

theorem ln_zero_iff {x : Real} (p : 0 < x) : ln x p = 0 ↔ x = 1 := by
  constructor
  · intro e
    rcases trichotomy x 1 with l|same|g
    · have h := ln_increasing p zero_lt_one l
      rw [ln_one,e] at h
      exact False.elim (lt_irrefl _ h)
    · exact same
    exact False.elim (ne_of_pos (ln_positive p g) e)
  rintro rfl
  exact ln_one

end Ecma262.ValueDomain.Real
