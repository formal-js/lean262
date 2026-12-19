module

public import Ecma262.ValueDomain.Multiplication

@[expose] public section

namespace Ecma262.ValueDomain.Real
set_option exponentiation.threshold 2200

/-- Least upper bounds, via the largest inhabited prefix at each
precision. In particular the binary value domain is order complete. -/
theorem complete (P : Real → Prop) (nonempty : ∃ x, P x)
    (bounded : ∃ b, ∀ x, P x → x ≤ b) :
    ∃ u, (∀ x, P x → x ≤ u) ∧ (∀ b, (∀ x, P x → x ≤ b) → u ≤ b) := by
  obtain ⟨a,pa⟩ := nonempty
  obtain ⟨b,hb⟩ := bounded
  let Q (n : Nat) (z : Int) := ∃ x, P x ∧ z = x.digits n
  have maxes (n : Nat) : ∃ k, Q n k ∧ ∀ j, Q n j → j ≤ k := by
    apply greatest _ ⟨_,a,pa,rfl⟩
    refine ⟨b.digits n,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact digits_mono (hb x hx) n
  let m := fun n => (maxes n).choose
  have hit (n : Nat) : ∃ x, P x ∧ m n = x.digits n := (maxes n).choose_spec.1
  have high (x) (p : P x) (n) : x.digits n ≤ m n :=
    (maxes n).choose_spec.2 _ ⟨x,p,rfl⟩
  let box : Enclosure := {
    lower := m
    upper := fun n => m n + 1
    valid := fun _ => by omega
    left := by
      intro i
      obtain ⟨x,p,e⟩ := hit i
      have := high x p (i+1)
      have := digit_bounds x i
      omega
    right := by
      intro i
      obtain ⟨x,p,e⟩ := hit (i+1)
      have := high x p i
      have := digit_bounds x i
      omega }
  have bounds (i) : m i ≤ box.limit.digits i ∧ box.limit.digits i ≤ m i + 1 := box.limit_bounds i
  refine ⟨box.limit,fun x p => le_of_digits 0 (fun n => ?_),fun y hy => le_of_digits 1 (fun n => ?_)⟩
  · have := high x p n; have := bounds n; omega
  obtain ⟨x,p,e⟩ := hit n
  have := digits_mono (hy x p) n
  have := bounds n
  omega

/-- The real 2^(-1076-i), for arbitrarily small positive perturbations. -/
def tiny (i : Nat) : Real :=
  ⟨0,⟨fun j => decide (j = i),true,by simp,fun j =>
    ⟨i+j+1,by omega,by simp; omega⟩⟩⟩

theorem tiny_pos (i : Nat) : 0 < tiny i := by
  change boundary 0 < tiny i
  exact (boundary_lt ..).mpr (.inr ⟨rfl,rfl⟩)

theorem tiny_digit (i n : Nat) (h : n ≤ i) : (tiny i).digits n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [digits,ih (by omega)]
    have ne : n ≠ i := by omega
    simp [tiny,ne]

theorem small (x y : Real) (pos : 0 < y) : ∃ t, 0 < t ∧ t*x < y := by
  obtain ⟨k,hk⟩ := archimedean x zero_lt_one
  rw [← ofInt_mul,mul_one] at hk
  obtain ⟨i,gap⟩ := digits_gap pos k.natAbs
  have f := digits_multiple k (tiny i) i
  rw [tiny_digit _ _ (Nat.le_refl _),Int.mul_zero] at f
  rw [digits_zero] at gap
  have step : multiple k (tiny i) < y := by
    rw [lt_iff_not_le]
    intro g
    have := digits_mono g i
    omega
  rw [← ofInt_mul] at step
  exact ⟨tiny i,tiny_pos i,by rw [mul_comm]; exact lt_trans (mul_lt_mul_pos hk (tiny_pos i)) step⟩

theorem positive_division (x : Real) {y : Real} (p : 0 < y) : ∃ z, z*y = x := by
  obtain ⟨q,⟨_,l,u⟩|⟨h,_⟩⟩ := positive_quotient x p
  · rw [← ofInt_mul] at l u
    have b (z : Real) (h : z*y ≤ x) : z ≤ ofInt (q+1) :=
      (mul_le_iff p ..).mp (le_trans h (.inl u))
    obtain ⟨z,high,least⟩ := complete (fun z => z*y ≤ x) ⟨_,l⟩ ⟨_,b⟩
    refine ⟨z,?_⟩
    rcases trichotomy (z*y) x with a|e|a
    · have g : 0 < x-z*y := by rw [lt_sub_iff,zero_add]; exact a
      obtain ⟨t,tp,s⟩ := small y _ g
      rw [lt_sub_iff] at s
      have up := high (t+z) (by rw [add_mul]; exact .inl s)
      have lt := (add_lt_add_iff 0 t z).mpr tp
      rw [zero_add] at lt
      exact False.elim ((lt_iff_not_le ..).mp lt up)
    · exact e
    have g : 0 < z*y-x := by rw [lt_sub_iff,zero_add]; exact a
    obtain ⟨t,tp,s⟩ := small y _ g
    rw [lt_sub_iff,add_comm,← lt_sub_iff,← sub_mul] at s
    have down := least (z-t) (fun w h => (mul_le_iff p ..).mp (le_trans h (.inl s)))
    rw [le_sub_iff,add_comm,← zero_add z] at down
    have lt := (add_lt_add_iff 0 t z).mpr tp
    simp only [zero_add] at down lt
    exact False.elim ((lt_iff_not_le ..).mp lt down)
  exact False.elim (lt_irrefl _ (lt_trans p h))


theorem division_exists (x y : Real) (nz : y ≠ 0) : ∃ z, z*y = x := by
  rcases trichotomy 0 y with p|e|g
  · exact positive_division x p
  · exact False.elim (nz e.symm)
  have h : 0 < -y := by simpa only [neg_zero] using (neg_lt 0 y).mpr g
  obtain ⟨z,s⟩ := positive_division (-x) h
  rw [mul_neg] at s
  exact ⟨z,by simpa only [neg_neg] using congrArg Neg.neg s⟩

/-- Partial in the divisor, as required for mathematical values. -/
noncomputable def divide (x y : Real) (nz : y ≠ 0) := (division_exists x y nz).choose

theorem divide_mul (x y : Real) (nz : y ≠ 0) : divide x y nz * y = x :=
  (division_exists x y nz).choose_spec

theorem cancel {a b y : Real} (nz : y ≠ 0) (h : a*y = b*y) : a = b := by
  have posCase {z : Real} (p : 0 < z) (g : a*z = b*z) : a = b :=
    le_antisymm ((mul_le_iff p ..).mp (.inr g)) ((mul_le_iff p ..).mp (.inr g.symm))
  rcases trichotomy 0 y with p|e|g
  · exact posCase p h
  · exact False.elim (nz e.symm)
  have ny : 0 < -y := by simpa only [neg_zero] using (neg_lt 0 y).mpr g
  exact posCase ny (by rw [mul_neg,mul_neg,h])

theorem divide_unique {x y z : Real} (nz : y ≠ 0) (h : z*y = x) : divide x y nz = z :=
  cancel nz ((divide_mul ..).trans h.symm)

theorem floor_division (x y : Real) (nz : y ≠ 0) : Quotient x y (divide x y nz).floor := by
  let z := divide x y nz
  have e : z*y = x := divide_mul ..
  have l : ofInt z.floor ≤ z := (floor_spec ..).mp (Int.le_refl _)
  have g : z < ofInt (z.floor+1) := by rw [lt_iff_not_le,← floor_spec]; omega
  rcases trichotomy 0 y with p|eq|h
  · have u := mul_lt_mul_pos g p
    have d := mul_le_mul_nonneg l (.inl p)
    rw [e,ofInt_mul] at u d
    exact .inl ⟨p,d,u⟩
  · exact False.elim (nz eq.symm)
  have ny : 0 < -y := by simpa only [neg_zero] using (neg_lt 0 y).mpr h
  have u := mul_lt_mul_pos g ny
  have d := mul_le_mul_nonneg l (.inl ny)
  rw [mul_neg,mul_neg,neg_lt,e,ofInt_mul] at u
  rw [mul_neg,mul_neg,neg_le,e,ofInt_mul] at d
  exact .inr ⟨h,d,u⟩

theorem modulo_eq (x y : Real) (nz : y ≠ 0) :
    modulo x y nz = x - ofInt (divide x y nz).floor * y := by
  rw [modulo,quotient_unique (quotient_exists x _ nz).choose_spec (floor_division x y nz),ofInt_mul]

theorem modulo_characterization (x y k : Real) (nz : y ≠ 0) :
    modulo x y nz = k ↔
      ((0 < y ∧ 0 ≤ k) ∨ (y < 0 ∧ k ≤ 0)) ∧
      k.abs < y.abs ∧ ∃ q : Int, x-k = ofInt q * y := by
  simp only [ofInt_mul]
  exact ⟨fun h => h ▸ modulo_spec x y nz,fun h => modulo_unique h nz⟩

end Ecma262.ValueDomain.Real
