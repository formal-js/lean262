module

public import Ecma262.ValueDomain.Additive

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.ValueDomain.Real

/-- Denominator of the nth signed binary prefix, including the unit
conversion from half-ticks. -/
def denominator (n : Nat) := 2 * (Number.scale : Int) * 2^n

theorem den_pos (n : Nat) : 0 < denominator n :=
  Int.mul_pos (Int.mul_pos (by decide) scale_pos) (Int.pow_pos (by decide))

theorem den_next (n : Nat) : denominator (n+1) = 2 * denominator n := by
  rw [denominator,denominator,Int.pow_succ]
  grind

def bound (x : Real) := (x.halves.natAbs : Int) + 1

theorem digit_size (x : Real) (n : Nat) :
    -(x.bound * denominator n) < x.digits n ∧ x.digits n < x.bound * denominator n := by
  induction n with
  | zero =>
    have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ denominator 0 from den_pos 0)
      (show 0 ≤ x.bound by unfold bound; omega)
    rw [digits]
    unfold bound at *
    omega
  | succ n ih =>
    have := digit_bounds x n
    rw [den_next,← Int.mul_assoc x.bound,Int.mul_comm _ 2,Int.mul_assoc]
    omega

def productBound (x y : Real) := x.bound + y.bound + 4

private theorem mul_step {a b a' b' s X Y : Int}
    (p : 0 < s) (x : -(X*s) < a ∧ a < X*s) (y : -(Y*s) < b ∧ b < Y*s)
    (u : 2*a ≤ a' ∧ a' ≤ 2*a+1) (v : 2*b ≤ b' ∧ b' ≤ 2*b+1) :
    2*(a*b/s)-(X+Y+4) ≤ a'*b'/(2*s) ∧ a'*b'/(2*s) ≤ 2*(a*b/s)+(X+Y+4) := by
  have lo := Int.ediv_mul_le (a*b) (Int.ne_of_gt p)
  have hi := (Int.ediv_lt_iff_lt_mul p).mp (show a*b/s < a*b/s + 1 by omega)
  rw [Int.add_mul,Int.one_mul] at hi
  have r : -(2*(X*s)+2*(Y*s)+1) ≤ a'*b'-4*(a*b) ∧
      a'*b'-4*(a*b) ≤ 2*(X*s)+2*(Y*s)+1 := by
    have ea : a' = 2*a ∨ a' = 2*a+1 := by omega
    have eb : b' = 2*b ∨ b' = 2*b+1 := by omega
    rcases ea with rfl|rfl <;> rcases eb with rfl|rfl <;> grind
  have l : (2*(a*b/s)-(X+Y+4))*(2*s) = 4*(a*b/s*s)-2*(X*s)-2*(Y*s)-8*s := by grind
  have h : (2*(a*b/s)+(X+Y+4))*(2*s) = 4*(a*b/s*s)+2*(X*s)+2*(Y*s)+8*s := by grind
  rw [Int.le_ediv_iff_mul_le (by omega),Int.ediv_le_iff_le_mul (by omega),l,h]
  omega

theorem mul_regular (x y : Real) :
    Regular (fun i => x.digits i * y.digits i / denominator i) (productBound x y) := by
  refine ⟨by unfold productBound bound; omega, fun n => ?_⟩
  rw [den_next]
  exact mul_step (den_pos n) (digit_size x n) (digit_size y n) (digit_bounds x n) (digit_bounds y n)

noncomputable instance : Mul Real where mul x y := (mul_regular x y).realize
instance : OfNat Real 1 where ofNat := ofInt 1

def error (x y : Real) := productBound x y + 1

/-- At every precision the enclosed product differs from the product
of its input prefixes by a bounded number of output units. -/
theorem digits_mul (x y : Real) (i : Nat) :
    -(error x y * denominator i) ≤ (x*y).digits i * denominator i - x.digits i * y.digits i ∧
    (x*y).digits i * denominator i - x.digits i * y.digits i ≤ error x y * denominator i := by
  have p := den_pos i
  have q : x.digits i * y.digits i / denominator i - productBound x y ≤ (x*y).digits i ∧
      (x*y).digits i ≤ x.digits i * y.digits i / denominator i + productBound x y :=
    (mul_regular x y).bounds i
  have l := Int.mul_le_mul_of_nonneg_right q.1 (Int.le_of_lt p)
  have h := Int.mul_le_mul_of_nonneg_right q.2 (Int.le_of_lt p)
  have lo := Int.ediv_mul_le (x.digits i * y.digits i) (Int.ne_of_gt p)
  have hi := (Int.ediv_lt_iff_lt_mul p).mp (show x.digits i*y.digits i/denominator i <
      x.digits i*y.digits i/denominator i+1 by omega)
  rw [Int.add_mul, Int.one_mul] at hi
  rw [Int.add_mul] at h
  rw [Int.sub_mul] at l
  rw [error,Int.add_mul,Int.one_mul]
  omega

theorem mul_comm (x y : Real) : x*y = y*x := by
  apply digits_ext (productBound x y + productBound y x)
  intro n
  have a := (mul_regular x y).bounds n
  have b := (mul_regular y x).bounds n
  rw [Int.mul_comm (y.digits n)] at b
  change (mul_regular x y).realize.digits n ≤ (mul_regular y x).realize.digits n + _ ∧
    (mul_regular y x).realize.digits n ≤ (mul_regular x y).realize.digits n + _
  omega


theorem ofInt_mul (q : Int) (x : Real) : ofInt q * x = multiple q x := by
  apply digits_ext (productBound (ofInt q) x + q.natAbs)
  intro n
  have a := (mul_regular (ofInt q) x).bounds n
  have b := digits_multiple q x n
  have e : (ofInt q).digits n * x.digits n / denominator n = q * x.digits n := by
    rw [show (ofInt q).digits n = q*denominator n from digits_ofInt q n,
        Int.mul_assoc,Int.mul_comm (denominator n),← Int.mul_assoc,Int.mul_ediv_cancel _
          (Int.ne_of_gt (den_pos n))]
  rw [e] at a
  change (mul_regular (ofInt q) x).realize.digits n ≤ _ ∧
    _ ≤ (mul_regular (ofInt q) x).realize.digits n + _
  omega

@[simp] theorem zero_mul (x : Real) : 0*x = 0 := (ofInt_mul 0 x).trans (multiple_zero x)
@[simp] theorem mul_zero (x : Real) : x*0 = 0 := (mul_comm x 0).trans (zero_mul x)
@[simp] theorem one_mul (x : Real) : 1*x = x := (ofInt_mul 1 x).trans (multiple_one x)
@[simp] theorem mul_one (x : Real) : x*1 = x := (mul_comm x 1).trans (one_mul x)

/-- Multiplying signed quantities with two-sided bounds. -/
private theorem bounds_mul {a b A B : Int} (x : -A ≤ a ∧ a ≤ A) (y : -B ≤ b ∧ b ≤ B) :
    -(A*B) ≤ a*b ∧ a*b ≤ A*B := by
  have pos : 0 ≤ B := by omega
  have l := Int.mul_le_mul_of_nonneg_right x.1 pos
  have h := Int.mul_le_mul_of_nonneg_right x.2 pos
  rw [Int.neg_mul] at l
  by_cases s : 0 ≤ a
  · have := Int.mul_le_mul_of_nonneg_left y.2 s
    have e := Int.mul_le_mul_of_nonneg_left y.1 s
    rw [Int.mul_neg] at e
    omega
  have := Int.mul_le_mul_of_nonpos_left (Int.le_of_lt (Int.lt_of_not_ge s)) y.2
  have e := Int.mul_le_mul_of_nonpos_left (Int.le_of_lt (Int.lt_of_not_ge s)) y.1
  rw [Int.mul_neg] at e
  omega

private theorem ext_scaled {x y : Real} (c : Int)
    (h : ∀ i, (x.digits i - y.digits i)*denominator i ≤ c*denominator i ∧
      (y.digits i - x.digits i)*denominator i ≤ c*denominator i) : x = y := by
  apply digits_ext c
  intro i
  have := Int.le_of_mul_le_mul_right (h i).1 (den_pos i)
  have := Int.le_of_mul_le_mul_right (h i).2 (den_pos i)
  omega

theorem add_mul (x y z : Real) : (x+y)*z = x*z+y*z := by
  apply ext_scaled (error (x+y) z + error x z + error y z + 2 + 2*z.bound)
  intro n
  have a := digits_mul (x+y) z n
  have b := digits_mul x z n
  have c := digits_mul y z n
  have d := digits_add (x*z) (y*z) n
  have e := digits_add x y n
  have f := digit_size z n
  have g := bounds_mul (show -2 ≤ (x+y).digits n - (x.digits n+y.digits n) ∧
    (x+y).digits n - (x.digits n+y.digits n) ≤ 2 by omega)
      (And.intro (Int.le_of_lt f.1) (Int.le_of_lt f.2))
  have l := Int.mul_le_mul_of_nonneg_right d.1 (Int.le_of_lt (den_pos n))
  have h := Int.mul_le_mul_of_nonneg_right d.2 (Int.le_of_lt (den_pos n))
  simp only [Int.add_mul,Int.sub_mul,Int.mul_assoc] at g l h ⊢
  omega

theorem mul_add (x y z : Real) : x*(y+z) = x*y+x*z := by
  rw [mul_comm,add_mul,mul_comm y,mul_comm z]

theorem mul_nonneg {x y : Real} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x*y := by
  apply le_of_digits (error x y)
  intro n
  have a := digits_mono hx n; have b := digits_mono hy n
  rw [digits_zero] at a b ⊢
  apply Int.le_of_mul_le_mul_right _ (den_pos n)
  rw [Int.zero_mul,Int.add_mul]
  have := Int.mul_nonneg a b
  have := digits_mul x y n
  omega

private theorem triple (x y z : Real) (n : Nat) :
    let c := error (x*y) z + error x y * z.bound
    let d := denominator n
    let diff := ((x*y)*z).digits n * d * d - x.digits n * y.digits n * z.digits n
    (-(c*d*d)) ≤ diff ∧ diff ≤ c*d*d := by
  have a := digits_mul (x*y) z n
  have b := digits_mul x y n
  have f := digit_size z n
  have p := Int.le_of_lt (den_pos n)
  have l := Int.mul_le_mul_of_nonneg_right a.1 p
  have h := Int.mul_le_mul_of_nonneg_right a.2 p
  have e := bounds_mul b (And.intro (Int.le_of_lt f.1) (Int.le_of_lt f.2))
  rw [Int.neg_mul,Int.sub_mul] at l
  rw [Int.sub_mul] at h
  have swap (a b d : Int) : a*d*b = a*b*d := by grind
  rw [Int.sub_mul,swap ((x*y).digits n) _ (denominator n),
    ← Int.mul_assoc (error x y * _),swap (error x y) z.bound _] at e
  simp only [Int.add_mul]
  omega

theorem mul_assoc (x y z : Real) : x*y*z = x*(y*z) := by
  rw [mul_comm x (y*z)]
  apply ext_scaled ((error (x*y) z + error x y * z.bound) + (error (y*z) x + error y z * x.bound))
  intro n
  have a := triple x y z n
  have b := triple y z x n
  simp only [Int.mul_comm (y.digits n * z.digits n) (x.digits n),
    ← Int.mul_assoc (x.digits n)] at b
  simp only [Int.add_mul] at a b
  constructor <;> apply Int.le_of_mul_le_mul_right _ (den_pos n) <;>
    simp only [Int.sub_mul,Int.add_mul] <;> omega

theorem neg_mul (x y : Real) : -x*y = -(x*y) := by
  have h : -x*y + x*y = 0 := by rw [← add_mul,neg_add,zero_mul]
  calc _ = (-x*y + x*y) + -(x*y) := by rw [add_assoc,add_neg,add_zero]
       _ = _ := by rw [h,zero_add]

theorem mul_neg (x y : Real) : x*(-y) = -(x*y) := by rw [mul_comm,neg_mul,mul_comm]

theorem sub_mul (x y z : Real) : (x-y)*z = x*z-y*z := by
  rw [sub_eq_add_neg,add_mul,neg_mul,sub_eq_add_neg]

theorem mul_sub (x y z : Real) : x*(y-z) = x*y-x*z := by
  rw [sub_eq_add_neg,mul_add,mul_neg,sub_eq_add_neg]

theorem mul_le_mul_nonneg {x y z : Real} (h : x ≤ y) (p : 0 ≤ z) : x*z ≤ y*z := by
  have q : 0 ≤ y-x := by rw [le_sub_iff,zero_add]; exact h
  have r := mul_nonneg q p
  rwa [sub_mul,le_sub_iff,zero_add] at r

theorem zero_lt_one : (0:Real) < 1 := (ofInt_lt 0 1).mpr (by decide)

theorem mul_pos {x y : Real} (hx : 0 < x) (hy : 0 < y) : 0 < x*y := by
  rcases mul_nonneg (.inl hx) (.inl hy) with h|h
  · exact h
  obtain ⟨k,hk⟩ := archimedean 1 hx
  rw [← ofInt_mul] at hk
  have ly := mul_le_mul_nonneg (.inl hk) (.inl hy)
  rw [one_mul,mul_assoc,← h,mul_zero] at ly
  exact False.elim ((lt_iff_not_le ..).mp hy ly)

theorem mul_lt_mul_pos {x y z : Real} (h : x < y) (p : 0 < z) : x*z < y*z := by
  have q : 0 < y-x := by rw [lt_sub_iff,zero_add]; exact h
  have r := mul_pos q p
  rwa [sub_mul,lt_sub_iff,zero_add] at r

theorem mul_le_iff {z : Real} (h : 0 < z) (x y : Real) : x*z ≤ y*z ↔ x ≤ y := by
  constructor
  · intro g
    rcases trichotomy x y with p|e|q
    · exact .inl p
    · exact .inr e
    exact False.elim ((lt_iff_not_le ..).mp (mul_lt_mul_pos q h) g)
  exact fun g => mul_le_mul_nonneg g (.inl h)

theorem mul_lt_iff {z : Real} (h : 0 < z) (x y : Real) : x*z < y*z ↔ x < y := by
  rw [lt_iff_not_le,mul_le_iff h,← lt_iff_not_le]

theorem mul_self_nonneg (a : Real) : 0 ≤ a*a := by
  rcases trichotomy 0 a with p|e|g
  · exact .inl (mul_pos p p)
  · rw [← e,zero_mul]; exact le_refl _
  have h : 0 < -a := by simpa only [neg_zero] using (neg_lt 0 a).mpr g
  simpa only [neg_mul,mul_neg,neg_neg] using (show (0:Real) ≤ -a * -a from .inl (mul_pos h h))

end Ecma262.ValueDomain.Real
