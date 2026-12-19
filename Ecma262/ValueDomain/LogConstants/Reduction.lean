module

public import Ecma262.ValueDomain.LogConstants.Interior

@[expose] public section

namespace Ecma262.ValueDomain.LogConstants
open Real

/-- Enclose the result of n consecutive square roots using only integer
arithmetic. Each iteration rounds the lower endpoint down and bounds
the upper endpoint by the successor of its integer square root. -/
def lower (d a : Nat) : Nat → Nat
  | 0 => a
  | n+1 => (lower d a n * d).sqrt

def upper (d b : Nat) : Nat → Nat
  | 0 => b
  | n+1 => (upper d b n * d).sqrt + 1

theorem square_le {x y : Real} (p : 0 ≤ x) (q : 0 ≤ y) (h : x*x ≤ y*y) : x ≤ y := by
  rcases trichotomy x y with l|e|g
  · exact .inl l
  · exact .inr e
  exact False.elim ((lt_iff_not_le ..).mp ((sq_lt_sq_iff q p).mpr g) h)

theorem ofNat_mono {a b : Nat} (h : a ≤ b) : ofInt a ≤ ofInt b :=
  (ofInt_le ..).mpr (by omega)

theorem nat_pos {a : Nat} (h : 0 < a) : 0 < ofInt a :=
  (ofInt_lt 0 _).mpr (by omega)

/-- Single reduction step, independent of the chosen denominator. -/
theorem tighten {x y : Real} {d a b : Nat} (hd : 0 < d) (py : 0 < y) (sq : y*y = x)
    (l : ofInt a ≤ x * ofInt d) (u : x * ofInt d ≤ ofInt b) :
    ofInt (a*d).sqrt ≤ y * ofInt d ∧ y * ofInt d ≤ ofInt ((b*d).sqrt+1 : Nat) := by
  have pd := nat_pos hd
  have sq' : y * ofInt d * (y * ofInt d) = x * ofInt d * ofInt d := by
    rw [← mul_assoc,mul_assoc y (ofInt d) y,mul_comm (ofInt d) y,← mul_assoc,sq]
  have low := mul_le_mul_nonneg l (.inl pd)
  have high := mul_le_mul_nonneg u (.inl pd)
  have p := mul_pos py pd
  constructor
  · apply square_le (ofNat_mono (Nat.zero_le _)) (.inl p)
    rw [sq']
    apply le_trans _ low
    rw [ofInt_product,ofInt_product,← Int.natCast_mul,← Int.natCast_mul]
    exact ofNat_mono (Nat.sqrt_le _)
  · apply square_le (.inl p) (ofNat_mono (Nat.zero_le _))
    rw [sq']
    apply le_trans high
    rw [ofInt_product,ofInt_product,← Int.natCast_mul,← Int.natCast_mul]
    exact ofNat_mono (Nat.le_of_lt (Nat.lt_succ_sqrt _))

theorem twice (x : Real) : x+x = ofInt 2*x := by
  have e : ofInt 2 = (1 : Real) + 1 := ofInt_add 1 1
  rw [e,add_mul,one_mul]

theorem reduce {x : Real} {d a b : Nat} (n : Nat) (px : 0 < x) (hd : 0 < d)
    (l : ofInt a ≤ x * ofInt d) (u : x * ofInt d ≤ ofInt b) :
    ∃ y : Real, ∃ py : 0 < y, ofInt (lower d a n) ≤ y * ofInt d ∧
      y * ofInt d ≤ ofInt (upper d b n) ∧
      ln x px = ofInt (2^n : Int) * ln y py := by
  induction n with
  | zero =>
    exact ⟨x,px,l,u,by rw [Int.pow_zero,show ofInt 1 = 1 from rfl,one_mul]⟩
  | succ n ih =>
    obtain ⟨v,pv,lo,hi,e⟩ := ih
    let y := v.sqrt (.inl pv)
    have sq : y*y = v := sqrt_sq ..
    have py : 0 < y := (sq_lt_sq_iff (le_refl 0) (sqrt_nonneg _ _)).mp
      (by rw [zero_mul,sq]; exact pv)
    have t := tighten hd py sq lo hi
    refine ⟨y,py,t.1,t.2,?_⟩
    have same (w z : Real) (pw : 0 < w) (pz : 0 < z) (eq : w = z) :
        ln w pw = ln z pz := by subst z; rfl
    have step := same _ _ pv (mul_pos py py) sq.symm
    rw [e,step,ln_product py py,twice,Int.pow_succ,← ofInt_product,mul_assoc]

/-- Natural logarithm enclosure from the exact reciprocal integral,
without evaluating any transcendental function. -/
theorem logarithm {x : Real} {d a b : Nat} (n : Nat) (px : 0 < x) (gt : 1 < x)
    (hd : 0 < d) (l : ofInt a ≤ x * ofInt d) (u : x * ofInt d ≤ ofInt b)
    (hl : d ≤ lower d a n) (hu : d ≤ upper d b n) :
    ofInt (↑(2^n * (lower d a n - d) : Nat)) ≤ ln x px * ofInt (upper d b n) ∧
    ln x px * ofInt d ≤ ofInt (↑(2^n * (upper d b n - d) : Nat)) := by
  obtain ⟨y,py,lo,hi,e⟩ := reduce n px hd l u
  have low := mul_le_mul_nonneg (ln_bounds py).1 (.inl (nat_pos hd))
  have high := mul_le_mul_nonneg (ln_bounds py).2 (.inl (nat_pos hd))
  rw [sub_mul,one_mul] at low high
  have pn : 0 ≤ ofInt (2^n : Int) := (ofInt_le 0 _).mpr (Int.pow_nonneg (by decide))
  have branchL := le_trans ((add_le_add_iff _ _ (-ofInt d)).mpr lo) low
  have branchU := le_trans high ((add_le_add_iff _ _ (-ofInt d)).mpr hi)
  rw [← sub_eq_add_neg,← ofInt_sub] at branchL branchU
  have e1 := mul_le_mul_left_nonneg pn branchL
  have e2 := mul_le_mul_left_nonneg pn branchU
  rw [ofInt_product,← mul_assoc,← mul_assoc,← e] at e1
  rw [ofInt_product,← mul_assoc,← e] at e2
  simp only [Int.natCast_mul, Int.natCast_pow,Int.natCast_sub hl,Int.natCast_sub hu,
    show ((2 : Nat):Int) = 2 from rfl]
  refine ⟨le_trans e1 ?_,e2⟩
  rw [mul_assoc]
  exact mul_le_mul_left_nonneg (.inl (ln_positive px gt)) hi

end Ecma262.ValueDomain.LogConstants
