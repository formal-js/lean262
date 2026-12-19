module

public import Ecma262.ValueDomain.Real

@[expose] public section

namespace Ecma262.ValueDomain.Real
open Memory.Waiters (Fraction)

/-- Signed integer prefix of the real, at a resolution of
2^(-1075-n). This is a floor, even for negative inputs. -/
def digits (x : Real) : Nat → Int
  | 0 => x.halves
  | n+1 => 2*x.digits n + (x.fraction.bitAt n).toNat

theorem digit_bounds (x : Real) (n : Nat) :
    2*x.digits n ≤ x.digits (n+1) ∧ x.digits (n+1) ≤ 2*x.digits n+1 := by
  rw [digits]
  have := (x.fraction.bitAt n).toNat_le
  omega

theorem digits_boundary (a : Int) (n : Nat) :
    (boundary a).digits n = a * 2^n := by
  induction n with
  | zero => simp [digits,boundary]
  | succ n ih =>
    rw [digits,ih,Int.pow_succ,← Int.mul_assoc a _ 2]
    change 2*(a*2^n)+0 = a*2^n*2
    omega

theorem digits_ofInt (a : Int) (n : Nat) :
    (ofInt a).digits n = a * ((2*(Number.scale : Int))*2^n) := by
  rw [ofInt,ofTicks,digits_boundary]
  grind

theorem digits_mono {x y : Real} (h : x ≤ y) (n : Nat) : x.digits n ≤ y.digits n := by
  rcases h with h|rfl
  · rcases h with lt|⟨eq,i,first,f,t⟩
    · suffices x.digits n < y.digits n by omega
      induction n with
      | zero => exact lt
      | succ n ih => have := digit_bounds x n; have := digit_bounds y n; omega
    suffices (n ≤ i ∧ x.digits n = y.digits n) ∨ x.digits n < y.digits n by omega
    induction n with
    | zero => exact .inl ⟨Nat.zero_le _,eq⟩
    | succ n ih =>
      rcases ih with ⟨le,prev⟩|lt
      · rw [digits,digits,prev]
        rcases Nat.eq_or_lt_of_le le with rfl|l
        · simp [f,t]; omega
        · exact .inl ⟨l,by rw [first _ l]⟩
      · have := digit_bounds x n; have := digit_bounds y n; omega
  exact Int.le_refl _

theorem digits_lt {x y : Real} (h : x < y) : ∃ n, x.digits n < y.digits n := by
  rcases h with lt | ⟨eq,i,first,f,t⟩
  · exact ⟨0,lt⟩
  have same : ∀ n, n ≤ i → x.digits n = y.digits n := by
    intro n l
    induction n with
    | zero => exact eq
    | succ n ih => rw [digits,digits,ih (by omega),first _ l]
  exact ⟨i+1,by simp [digits,same i (Nat.le_refl _),f,t]; omega⟩

theorem digits_gap {x y : Real} (h : x < y) (b : Int) :
    ∃ n, x.digits n + b < y.digits n := by
  obtain ⟨i,lt⟩ := digits_lt h
  obtain ⟨j,le,f⟩ := x.fraction.canonical i
  have inc : ∀ n, i ≤ n → x.digits n < y.digits n := by
    intro n hn
    induction n with
    | zero => rw [show 0 = i by omega]; exact lt
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le hn with e|l
      · rw [← e]; exact lt
      have := digit_bounds x n; have := digit_bounds y n; have := ih (by omega); omega
  have grow (k : Nat) : x.digits (j+1+k) + (k:Int) + 1 < y.digits (j+1+k) := by
    induction k with
    | zero =>
      have := inc j le
      have := digit_bounds y j
      rw [Nat.add_zero,digits,f]
      simp only [Bool.toNat_false]
      omega
    | succ k ih =>
      have := digit_bounds x (j+1+k)
      have := digit_bounds y (j+1+k)
      rw [← Nat.add_assoc]
      omega
  exact ⟨_,Int.lt_of_le_of_lt (by omega) (grow b.toNat)⟩

theorem le_of_digits {x y : Real} (b : Int) (h : ∀ n, x.digits n ≤ y.digits n + b) : x ≤ y := by
  rcases trichotomy x y with lt|e|gt
  · exact .inl lt
  · exact .inr e
  obtain ⟨n,d⟩ := digits_gap gt b
  exact False.elim (Int.not_le_of_gt d (h n))

theorem le_antisymm {x y : Real} (a : x ≤ y) (b : y ≤ x) : x = y := by
  rcases a with a|e
  · rcases b with b|e
    · exact False.elim (lt_irrefl _ (lt_trans a b))
    exact e.symm
  exact e

theorem le_trans {x y z : Real} (a : x ≤ y) (b : y ≤ z) : x ≤ z := by
  rcases a with a | rfl
  · rcases b with b | rfl
    · exact .inl (lt_trans a b)
    exact .inl a
  exact b

theorem le_refl (x : Real) : x ≤ x := .inr rfl

theorem lt_iff_not_le (x y : Real) : x < y ↔ ¬ y ≤ x := by
  constructor
  · rintro h (h'|rfl)
    · exact lt_irrefl _ (lt_trans h h')
    exact lt_irrefl _ h
  intro h
  rcases trichotomy x y with l|e|g
  · exact l
  · exact False.elim (h (.inr e.symm))
  exact False.elim (h (.inl g))

theorem digits_ext {x y : Real} (b : Int)
    (h : ∀ n, x.digits n ≤ y.digits n + b ∧ y.digits n ≤ x.digits n + b) : x = y :=
  le_antisymm (le_of_digits b (fun n => (h n).1)) (le_of_digits b (fun n => (h n).2))


theorem greatest (P : Int → Prop) (witness : ∃ n, P n)
    (bounded : ∃ b, ∀ i, P i → i ≤ b) : ∃ m, P m ∧ ∀ i, P i → i ≤ m := by
  obtain ⟨b,hb⟩ := bounded
  obtain ⟨n,hn⟩ := witness
  suffices aux : ∀ d : Nat, ∀ j : Int, b-j ≤ d → P j → ∃ m, P m ∧ ∀ i, P i → i ≤ m from
    aux (b-n).toNat n (by omega) hn
  intro d
  induction d with
  | zero => exact fun j le p => ⟨j,p,fun i hi => Int.le_trans (hb i hi) (by omega)⟩
  | succ d ih =>
    intro j hj p
    by_cases more : ∃ i, j < i ∧ P i
    · obtain ⟨i,gt,hi⟩ := more; exact ih i (by omega) hi
    exact ⟨j,p,fun i hi => Int.le_of_not_gt (fun gt => more ⟨i,gt,hi⟩)⟩

/-- Nested nonempty closed dyadic intervals, in units of 2^(-1075-n).
No uniqueness or convergence rate is assumed at construction. -/
structure Enclosure where
  lower : Nat → Int
  upper : Nat → Int
  valid : ∀ i, lower i ≤ upper i
  left : ∀ i, 2 * lower i ≤ lower (i+1)
  right : ∀ i, upper (i+1) ≤ 2 * upper i

namespace Enclosure

def Fits (s : Enclosure) (i : Nat) (k : Int) := ∀ j : Nat, k * 2^j ≤ s.upper (i+j)

theorem fits_lower (s : Enclosure) (i : Nat) : s.Fits i (s.lower i) := by
  intro j
  apply Int.le_trans _ (s.valid (i+j))
  induction j with
  | zero => simp
  | succ j ih =>
    have := s.left (i+j)
    rw [Int.pow_succ, ← Int.mul_assoc, ← Nat.add_assoc]
    omega

theorem fits_le (s : Enclosure) (i : Nat) (k : Int) (h : s.Fits i k) : k ≤ s.upper i := by
  simpa using h 0

theorem exists_best (s : Enclosure) (i : Nat) :
    ∃ k, s.Fits i k ∧ ∀ z, s.Fits i z → z ≤ k :=
  greatest _ ⟨_,s.fits_lower i⟩ ⟨_,s.fits_le i⟩

noncomputable def best (s : Enclosure) (i : Nat) : Int := (s.exists_best i).choose

theorem best_fits (s : Enclosure) (i : Nat) : s.Fits i (s.best i) :=
  (s.exists_best i).choose_spec.1

theorem le_best (s : Enclosure) {i : Nat} (k : Int) (h : s.Fits i k) : k ≤ s.best i :=
  (s.exists_best i).choose_spec.2 _ h

theorem fits_next (s : Enclosure) (i : Nat) (k : Int) :
    s.Fits (i+1) (2*k) ↔ s.Fits i k := by
  constructor
  · intro h j
    have hi := h j
    rw [Int.mul_assoc,Nat.add_right_comm] at hi
    have := s.right (i+j)
    omega
  intro h j
  have hi := h (j+1)
  rwa [Int.pow_succ,← Int.mul_assoc,Nat.add_comm j,← Nat.add_assoc,Int.mul_comm _ 2,
    ← Int.mul_assoc] at hi

theorem step (s : Enclosure) (i : Nat) :
    2*s.best i ≤ s.best (i+1) ∧ s.best (i+1) ≤ 2*s.best i + 1 := by
  refine ⟨s.le_best _ ((s.fits_next i _).mpr (s.best_fits i)),?_⟩
  apply Int.le_of_not_gt
  intro bad
  have : s.Fits (i+1) (2*(s.best i+1)) := fun j =>
    Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega) (by exact Int.pow_nonneg (by decide)))
      (s.best_fits (i+1) j)
  have := s.le_best _ ((s.fits_next i _).mp this)
  omega

/-- A binary expansion made by taking all the greatest lower
dyadics cannot have a tail of ones. With such a tail the next
integer at the preceding precision would also fit every upper bound. -/
theorem canonical (s : Enclosure) (i : Nat) :
    ∃ j, i ≤ j ∧ s.best (j+1) = 2*s.best j := by
  apply Classical.byContradiction
  intro h
  have grow (j : Nat) : s.best (i+j) = (s.best i+1)*2^j-1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have ne : s.best (i+j+1) ≠ 2*s.best (i+j) := fun e => h ⟨i+j,by omega,e⟩
      have := s.step (i+j)
      rw [Int.pow_succ,← Int.mul_assoc,← Nat.add_assoc]; omega
  have fits : s.Fits i (s.best i+1) := by
    intro j
    have high := s.fits_le _ _ (s.best_fits (i+j+1))
    have := s.right (i+j)
    have next := grow (j+1)
    rw [Int.pow_succ, ← Int.mul_assoc, ← Nat.add_assoc] at next
    omega
  have := s.le_best _ fits
  omega


noncomputable def digit (s : Enclosure) (i : Nat) := decide (s.best (i+1) ≠ 2*s.best i)

noncomputable def fraction (s : Enclosure) : Fraction := by
  classical
  refine ⟨s.digit,decide (∃ i, s.digit i = true),by simp,?_⟩
  intro i
  obtain ⟨j,ij,e⟩ := s.canonical i
  exact ⟨j,ij,by simp [digit,e]⟩

noncomputable def limit (s : Enclosure) : Real := ⟨s.best 0,s.fraction⟩

theorem limit_digits (s : Enclosure) (i : Nat) : s.limit.digits i = s.best i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [digits,ih]
    change 2 * s.best i + (s.digit i).toNat = _
    have := s.step i
    by_cases e : s.best (i+1) = 2*s.best i
    · simp [digit,e]
    simp [digit,e]
    omega

theorem limit_bounds (s : Enclosure) (i : Nat) :
    s.lower i ≤ s.limit.digits i ∧ s.limit.digits i ≤ s.upper i := by
  rw [limit_digits]
  exact ⟨s.le_best _ (s.fits_lower i),s.fits_le _ _ (s.best_fits i)⟩

end Enclosure

/-- A bounded per-step error gives a canonical real. All error bounds
refer to integer prefixes, so their actual width goes to zero. -/
structure Regular (f : Nat → Int) (c : Int) : Prop where
  nonneg : 0 ≤ c
  step : ∀ n, 2*f n - c ≤ f (n+1) ∧ f (n+1) ≤ 2*f n + c

namespace Regular

def enclose (h : Regular f c) : Enclosure where
  lower n := f n - c
  upper n := f n + c
  valid _ := by have := h.nonneg; omega
  left n := by have := h.step n; omega
  right n := by have := h.step n; omega

noncomputable def realize (h : Regular f c) := h.enclose.limit

theorem bounds (h : Regular f c) (n : Nat) :
    f n - c ≤ h.realize.digits n ∧ h.realize.digits n ≤ f n + c :=
  h.enclose.limit_bounds n

theorem unique (h : Regular f c) {x : Real} (b : Int)
    (a : ∀ n, f n - b ≤ x.digits n ∧ x.digits n ≤ f n + b) : h.realize = x := by
  apply digits_ext (b+c)
  intro n
  have := h.bounds n
  have := a n
  omega

end Regular
end Ecma262.ValueDomain.Real
