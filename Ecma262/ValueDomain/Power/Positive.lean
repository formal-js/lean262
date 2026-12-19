module

public import Ecma262.ValueDomain.LogConstants.Exp
public import Ecma262.ValueDomain.Pi.Algebra

@[expose] public section

namespace Ecma262.ValueDomain.Real
open scoped Algebra

/-- The mathematical power of a positive base with an arbitrary real
exponent, using the exact inverse of the logarithm. -/
noncomputable def positivePower (x y : Real) (p : 0 < x) : Real := exp (y * ln x p)

theorem positivePower_pos (x y : Real) (p : 0 < x) : 0 < positivePower x y p :=
  exp_positive _

theorem ln_positivePower (x y : Real) (p : 0 < x) :
    ln (positivePower x y p) (positivePower_pos ..) = y * ln x p := ln_exp _

theorem positivePower_characterization {x y z : Real} (px : 0 < x) (pz : 0 < z) :
    positivePower x y px = z ↔ ln z pz = y * ln x px := by
  constructor
  · rintro rfl; exact ln_positivePower _ _ _
  exact fun e => ln_injective (positivePower_pos ..) pz ((ln_positivePower ..).trans e.symm)

theorem positivePower_zero {x : Real} (p : 0 < x) : positivePower x 0 p = 1 := by
  rw [positivePower,zero_mul,exp_zero]

theorem positivePower_one {x : Real} (p : 0 < x) : positivePower x 1 p = x := by
  rw [positivePower,one_mul,exp_ln]

theorem one_positivePower (y : Real) : positivePower 1 y zero_lt_one = 1 := by
  rw [positivePower,ln_one,mul_zero,exp_zero]

theorem e_positivePower (x : Real) : positivePower e x e_positive = exp x := by
  rw [positivePower,ln_e,mul_one]

theorem positivePower_add {x : Real} (p : 0 < x) (y z : Real) :
    positivePower x (y+z) p = positivePower x y p * positivePower x z p := by
  simp only [positivePower,add_mul,exp_add]

theorem positivePower_product {x y : Real} (p : 0 < x) (q : 0 < y) (z : Real) :
    positivePower (x*y) z (mul_pos p q) = positivePower x z p * positivePower y z q := by
  simp only [positivePower,ln_product p q,mul_add,exp_add]

theorem positivePower_mul {x : Real} (p : 0 < x) (y z : Real) :
    positivePower (positivePower x y p) z (positivePower_pos ..) = positivePower x (y*z) p := by
  change exp (z * ln (positivePower x y p) (positivePower_pos ..)) = exp _
  rw [ln_positivePower,← mul_assoc,mul_comm z y]

theorem positivePower_neg {x : Real} (p : 0 < x) (y : Real) :
    positivePower x (-y) p = divide 1 (positivePower x y p) (ne_of_pos (positivePower_pos ..)) := by
  symm
  apply divide_unique
  rw [← positivePower_add,neg_add,positivePower_zero]

theorem positivePower_strict {x y z : Real} (p : 0 < x) (q : 0 < y) (gt : x < y) (h : 0 < z) :
    positivePower x z p < positivePower y z q := by
  rw [← ln_lt (positivePower_pos ..) (positivePower_pos ..),ln_positivePower,ln_positivePower,
    mul_comm z,mul_comm z,mul_lt_iff h]
  exact ln_increasing p q gt

theorem positivePower_nat {x : Real} (p : 0 < x) (n : Nat) :
    positivePower x (ofInt n) p = x ^ n := by
  induction n with
  | zero => exact positivePower_zero p
  | succ n ih =>
    rw [Int.natCast_succ,ofInt_add,positivePower_add,show ofInt 1 = 1 from rfl,
      positivePower_one,ih]
    rfl

theorem ofInt_pow (a : Int) (n : Nat) : ofInt (a^n) = (ofInt a)^n := by
  induction n with
  | zero => rw [Int.pow_zero];rfl
  | succ n ih => rw [Int.pow_succ,← ofInt_product,ih]; rfl

theorem inverse_power {x b : Real} (p : 0 < x) (gt : 1 < b) :
    positivePower b (logBase b x gt p) (lt_trans zero_lt_one gt) = x := by
  rw [positivePower,logBase_mul_ln,exp_ln]

theorem power_inverse {b : Real} (gt : 1 < b) (x : Real) :
    logBase b (positivePower b x (lt_trans zero_lt_one gt)) gt (positivePower_pos ..) = x := by
  apply cancel (ne_of_pos (ln_positive _ gt))
  rw [logBase_mul_ln,ln_positivePower]

/-- If the exponent is the rational a/b, b positive, the power is
the unique positive solution of z^b = x^a. -/
theorem positivePower_rational {x z : Real} (p : 0 < x) (q : 0 < z) (a b : Nat) (h : 0 < b) :
    positivePower x (divide (ofInt a) (ofInt b) (ofInt_nonzero (by omega))) p = z ↔
      z^b = x^a := by
  let r := divide (ofInt a) (ofInt b) (ofInt_nonzero (by omega))
  have eq : r * ofInt b = ofInt a := divide_mul ..
  have pb : 0 < ofInt b := (ofInt_lt 0 _).mpr (by omega)
  rw [← positivePower_nat p,← positivePower_nat q,positivePower_characterization p q]
  constructor
  · intro e
    apply ln_injective (positivePower_pos ..) (positivePower_pos ..)
    rw [ln_positivePower,ln_positivePower,e,← mul_assoc,mul_comm (ofInt b),eq]
  intro e
  have f : ln (positivePower z (ofInt b) q) (positivePower_pos ..) =
      ln (positivePower x (ofInt a) p) (positivePower_pos ..) := by
    have same (u v : Real) (pu : 0 < u) (pv : 0 < v) (h : u = v) :
        ln u pu = ln v pv := by subst v; rfl
    exact same _ _ _ _ e
  rw [ln_positivePower,ln_positivePower] at f
  apply cancel (ne_of_pos pb)
  rw [mul_comm _ (ofInt b),f,mul_comm _ (ofInt b),← mul_assoc,mul_comm (ofInt b),eq]

end Ecma262.ValueDomain.Real
