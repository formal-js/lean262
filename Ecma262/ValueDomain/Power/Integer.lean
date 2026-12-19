module

public import Ecma262.ValueDomain.Power.Positive

@[expose] public section

namespace Ecma262.ValueDomain.Real
open scoped Algebra
open Classical

theorem abs_positive {x : Real} (nz : x ≠ 0) : 0 < x.abs := by
  rcases trichotomy x 0 with h|e|h
  · rw [abs_negative h]
    simpa only [neg_zero] using (neg_lt 0 x).mpr h
  · exact False.elim (nz e)
  rw [abs_nonnegative (.inl h)]
  exact h

/-- Integer exponents allow both signs of a nonzero real base.
The parity of negative odd integers is computed with Euclidean mod. -/
noncomputable def integerPower (x : Real) (z : Int) (nz : x ≠ 0) : Real :=
  let m := positivePower x.abs (ofInt z) (abs_positive nz)
  if x < 0 ∧ z % 2 = 1 then -m else m

theorem integerPower_positive {x : Real} (p : 0 < x) (z : Int) :
    integerPower x z (ne_of_pos p) = positivePower x (ofInt z) p := by
  have e : ¬x < 0 := fun h => lt_irrefl _ (lt_trans p h)
  have eq (a b : Real) (pa : 0 < a) (pb : 0 < b) (h : a = b) :
      positivePower a (ofInt z) pa = positivePower b (ofInt z) pb := by subst b; rfl
  simp only [integerPower,e,false_and,ite_false]
  exact eq _ _ _ _ (abs_nonnegative (.inl p))

theorem integerPower_add {x : Real} (nz : x ≠ 0) (i j : Int) :
    integerPower x (i+j) nz = integerPower x i nz * integerPower x j nz := by
  simp only [integerPower, ofInt_add, positivePower_add]
  by_cases h : x < 0
  · simp only [h,true_and]
    split <;> split <;> split <;>
      first | omega | simp [neg_mul,mul_neg]
  simp [h]

theorem integerPower_zero {x : Real} (nz : x ≠ 0) : integerPower x 0 nz = 1 := by
  simp only [integerPower,show (0:Int)%2 ≠ 1 by decide,and_false,ite_false]
  exact positivePower_zero _

theorem integerPower_one {x : Real} (nz : x ≠ 0) : integerPower x 1 nz = x := by
  simp only [integerPower,show (1:Int)%2 = 1 by decide,and_true,show ofInt 1 = 1 by rfl,
    positivePower_one]
  split
  next neg => rw [abs_negative neg,neg_neg]
  next notNeg =>
    have h : 0 ≤ x := Classical.byContradiction (fun e => notNeg ((lt_iff_not_le x 0).mpr e))
    exact abs_nonnegative h

theorem integerPower_nat {x : Real} (nz : x ≠ 0) (n : Nat) :
    integerPower x n nz = x^n := by
  induction n with
  | zero => exact integerPower_zero _
  | succ n ih => rw [Int.natCast_succ,integerPower_add,ih,integerPower_one];rfl

theorem integerPower_nonzero {x : Real} (nz : x ≠ 0) (n : Int) : integerPower x n nz ≠ 0 := by
  have inv : integerPower x n nz * integerPower x (-n) nz = 1 := by
    rw [← integerPower_add,Int.add_right_neg,integerPower_zero]
  intro e
  rw [e,zero_mul] at inv
  exact ne_of_pos zero_lt_one inv.symm

theorem integerPower_neg {x : Real} (nz : x ≠ 0) (n : Int) :
    integerPower x (-n) nz = divide 1 (integerPower x n nz) (integerPower_nonzero nz n) := by
  symm
  apply divide_unique
  rw [← integerPower_add,Int.add_left_neg,integerPower_zero]

theorem integerPower_negative_iff {x : Real} (nz : x ≠ 0) (n : Int) :
    integerPower x n nz < 0 ↔ x < 0 ∧ n%2 = 1 := by
  let m := positivePower x.abs (ofInt n) (abs_positive nz)
  have p : 0 < m := positivePower_pos ..
  simp only [integerPower]
  split
  next h =>
    exact ⟨fun _ => h,fun _ => by simpa only [neg_zero] using (neg_lt m 0).mpr p⟩
  next h => exact iff_of_false (fun g => lt_irrefl _ (lt_trans p g)) h

/-- Domain of the ordinary mathematical power in the final step of
Number::exponentiate. Zero bases and zero exponents are handled earlier.
A negative base is admitted here only for integral exponents. -/
def PowerDomain (x y : Real) : Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧ (0 < x ∨ ∃ i : Int, y = ofInt i)

noncomputable def powerIdeal (x y : Real) (h : PowerDomain x y) : Real :=
  if p : 0 < x then positivePower x y p else integerPower x y.floor h.1

theorem powerIdeal_positive {x y : Real} (h : PowerDomain x y) (p : 0 < x) :
    powerIdeal x y h = positivePower x y p := by rw [powerIdeal,dite_eq_left p]

theorem powerIdeal_integral {x y : Real} (h : PowerDomain x y) {i : Int} (e : y = ofInt i) :
    powerIdeal x y h = integerPower x i h.1 := by
  subst y
  unfold powerIdeal
  split
  next p => exact (integerPower_positive p i).symm
  rw [floor_ofInt]

theorem powerIdeal_nonzero {x y : Real} (h : PowerDomain x y) : powerIdeal x y h ≠ 0 := by
  rcases h.2.2 with p|⟨i,e⟩
  · rw [powerIdeal_positive h p]; exact ne_of_pos (positivePower_pos ..)
  rw [powerIdeal_integral h e]
  exact integerPower_nonzero _ _

end Ecma262.ValueDomain.Real
