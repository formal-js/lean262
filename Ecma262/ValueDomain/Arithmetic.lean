module

public import Ecma262.ValueDomain.Division
public import Ecma262.ValueDomain.Numeric
public import Ecma262.ArithmeticProof

@[expose] public section

namespace Ecma262.ValueDomain.Real
open Number (scale)
open Number.Rounding

set_option exponentiation.threshold 2200

theorem ofInt_product (a b : Int) : ofInt a * ofInt b = ofInt (a*b) := by
  rw [ofInt_mul,multiple_ofInt]

theorem boundary_mul (i d : Int) : boundary i * ofInt d = boundary (i*d) := by
  rw [mul_comm,ofInt_mul]
  apply digits_ext d.natAbs
  intro n
  have h := digits_multiple d (boundary i) n
  rw [digits_boundary, ← Int.mul_assoc,Int.mul_comm d i] at h
  rw [digits_boundary]
  omega

theorem ticks_scale (z : Int) : ofTicks z * ofInt scale = ofInt z := by
  rw [ofTicks,boundary_mul,Int.mul_assoc]
  rfl

theorem boundary_order (i j : Int) : boundary i < boundary j ↔ i < j := lt_boundary _ _

theorem boundary_eq (i j : Int) : boundary i = boundary j ↔ i = j := by
  exact ⟨fun e => congrArg halves e,fun e => congrArg boundary e⟩

theorem rational_boundary {x : Real} {z : Int} {d : Nat} (hd : 0 < d)
    (r : x * ofInt d = ofTicks z) (i : Int) :
    (x < boundary i ↔ 2*z < i*d) ∧ (boundary i < x ↔ i*d < 2*z) ∧
      (x = boundary i ↔ 2*z = i*d) := by
  have pos : 0 < ofInt d := (ofInt_lt 0 d).mpr (by omega)
  have nz : ofInt d ≠ 0 := by intro h; rw [h] at pos; exact lt_irrefl _ pos
  rw [← mul_lt_iff pos x,← mul_lt_iff pos (boundary i),boundary_mul,r,ofTicks,
    boundary_order,boundary_order]
  refine ⟨Iff.rfl,Iff.rfl,?_⟩
  rw [← boundary_eq,← boundary_mul i d]
  exact ⟨fun e => r.symm.trans (congrArg (· * ofInt d) e),fun e => cancel nz (r.trans e)⟩

/-- The original rational rounding implementation and the arbitrary
real implementation agree at *every* rational point, including both
underflow and overflow ties. -/
theorem roundTicks_agrees {x : Real} {z : Int} {d : Nat} (hd : 0 < d)
    (r : x * ofInt d = ofTicks z) :
    x.toNumber = Number.roundTicks (decide (z < 0)) z.natAbs d hd := by
  obtain ⟨k,win,out⟩ := Number.roundTicks_correct z d hd
  have best : BestSigned x.classifier 4 k := by
    refine ⟨win.1,?_⟩
    intro j hj ne
    have diff : coordinate j ≠ coordinate k := fun h => ne (coordinate_injective h)
    obtain ⟨lo,hi,tie⟩ := rational_boundary hd r (coordinate k + coordinate j)
    rw [Int.add_mul] at lo hi tie
    have p : (coordinate j < coordinate k ↔ coordinate j*d < coordinate k*d) ∧
        (coordinate k < coordinate j ↔ coordinate k*d < coordinate j*d) := by
      have h : 0 < (d:Int) := by omega
      exact ⟨⟨fun a => Int.mul_lt_mul_of_pos_right a h,
              fun a => Int.lt_of_mul_lt_mul_right a (Int.le_of_lt h)⟩,
        ⟨fun a => Int.mul_lt_mul_of_pos_right a h,
          fun a => Int.lt_of_mul_lt_mul_right a (Int.le_of_lt h)⟩⟩
    have neq : coordinate k*d ≠ coordinate j*d := fun e =>
      diff (Int.eq_of_mul_eq_mul_right (by omega) e.symm)
    have w := win.2 j hj ne
    unfold Number.Rounding.error at w ⊢
    simp only [show ((4 : Nat) : Int) = 4 by rfl]
    rw [← closer_iff,← tie_iff _ diff,closer,lo,hi,tie,p.1,p.2]
    omega
  obtain ⟨j,hj,hout⟩ := Number.roundTicks_correct x.classifier 4 (by decide)
  have e : x.classifier < 0 ↔ z < 0 := by
    have sign := (rational_boundary hd r 0).1
    have chk := classifier_lt x 0
    rw [Int.zero_mul] at sign
    rw [Int.mul_zero] at chk
    exact chk.trans (sign.trans (by omega))
  rw [toNumber,← hout,← out,hj.unique best]
  simp only [materialize,e]

theorem numberFor_iff {x : Real} {a : Int} {d : Nat} (hd : 0 < d)
    (r : x * ofInt d = ofInt a) (n : Number) : Number.NumberFor a d n ↔ n = x.toNumber := by
  have eq := roundTicks_agrees (z := a*scale) hd r
  rw [Number.rational_iff _ _ hd]
  rw [eq,Int.natAbs_mul,Int.natAbs_natCast]
  have neg : a * (scale:Int) < 0 ↔ a < 0 :=
    ⟨fun h => Int.lt_of_not_ge (fun g => Int.not_le_of_gt h
      (Int.mul_nonneg g (Int.le_of_lt scale_pos))),
      fun h => Int.mul_neg_of_neg_of_pos h scale_pos⟩
  simp only [neg,eq_comm]


theorem ofInt_nonzero {a : Int} (h : a ≠ 0) : ofInt a ≠ 0 := fun e => h (ofInt_inj.mp e)

theorem ofInt_sub (x y : Int) : ofInt (x-y) = ofInt x - ofInt y := by
  rw [Int.sub_eq_add_neg,ofInt_add,ofInt_neg,sub_eq_add_neg]

theorem rational_floor {x : Real} {a b : Int} (p : 0 < b)
    (eq : x * ofInt b = ofInt a) : x.floor = a/b := by
  have pb : 0 < ofInt b := (ofInt_lt ..).mpr p
  have all (k : Int) : k ≤ x.floor ↔ k ≤ a/b := by
    rw [floor_spec,← mul_le_iff pb,eq,ofInt_product,ofInt_le,Int.le_ediv_iff_mul_le p]
  exact Int.le_antisymm ((all _).mp (Int.le_refl _)) ((all _).mpr (Int.le_refl _))

theorem rational_truncate_pos {x : Real} {a b : Int} (p : 0 < b)
    (eq : x * ofInt b = ofInt a) : x.truncate = a.tdiv b := by
  have pb : 0 < ofInt b := (ofInt_lt ..).mpr p
  have neg : x < 0 ↔ a < 0 := by
    rw [← mul_lt_iff pb,zero_mul,eq]
    exact ofInt_lt _ _
  by_cases h : a < 0
  · have e : -x * ofInt b = ofInt (-a) := by rw [neg_mul,eq,ofInt_neg]
    rw [truncate_eq_negative (neg.mpr h),rational_floor p e,
        ← Int.tdiv_eq_ediv_of_nonneg (by omega),Int.neg_tdiv,Int.neg_neg]
  have nn : ¬ x.halves < 0 := fun l => h (neg.mp ((lt_boundary x 0).mpr l))
  rw [truncate,ite_eq_right nn,rational_floor p eq,Int.tdiv_eq_ediv_of_nonneg (by omega)]

theorem rational_truncate {x : Real} {a b : Int} (nz : b ≠ 0)
    (eq : x * ofInt b = ofInt a) : x.truncate = a.tdiv b := by
  by_cases p : 0 < b
  · exact rational_truncate_pos p eq
  have e : x * ofInt (-b) = ofInt (-a) := by rw [ofInt_neg,mul_neg,eq,ofInt_neg]
  rw [rational_truncate_pos (by omega) e,Int.neg_tdiv,Int.tdiv_neg,Int.neg_neg]

theorem bigint_divide (x y : Int) (nz : y ≠ 0) :
    BigInt.divide x y = .ok (divide (ofInt x) (ofInt y) (ofInt_nonzero nz)).truncate := by
  rw [BigInt.divide,ite_eq_right nz,rational_truncate nz (divide_mul ..)]

theorem bigint_remainder (x y : Int) (nz : y ≠ 0) :
    (BigInt.remainder x y).map ofInt =
      .ok (ofInt x - ofInt y * ofInt (divide (ofInt x) (ofInt y) (ofInt_nonzero nz)).truncate) := by
  rw [BigInt.remainder,ite_eq_right nz,rational_truncate nz (divide_mul ..),
      ofInt_product,← ofInt_sub]
  rfl

theorem ticks_add (a b : Int) : ofTicks a + ofTicks b = ofTicks (a+b) := by
  apply cancel (ofInt_nonzero (Int.ne_of_gt scale_pos))
  rw [add_mul,ticks_scale,ticks_scale,ticks_scale,ofInt_add]

theorem ticks_sub (a b : Int) : ofTicks a - ofTicks b = ofTicks (a-b) := by
  apply cancel (ofInt_nonzero (Int.ne_of_gt scale_pos))
  rw [sub_mul,ticks_scale,ticks_scale,ticks_scale,ofInt_sub]

theorem ticks_product (a b : Int) :
    (ofTicks a * ofTicks b) * ofInt ((scale * scale : Nat) : Int) = ofInt (a*b) := by
  rw [Int.natCast_mul,← ofInt_product,← mul_assoc, mul_assoc (ofTicks a),ticks_scale,
      mul_comm (ofTicks a),mul_assoc,ticks_scale,mul_comm,ofInt_product]

theorem ticks_nonzero {a : Int} (h : a ≠ 0) : ofTicks a ≠ 0 :=
  fun e => h (ofTicks_inj.mp e)

theorem ticks_quotient (a b : Int) (nz : b ≠ 0) :
    divide (ofTicks a) (ofTicks b) (ticks_nonzero nz) * ofInt b = ofInt a := by
  have h := congrArg (· * ofInt scale) (divide_mul (ofTicks a) (ofTicks b) (ticks_nonzero nz))
  rwa [mul_assoc,ticks_scale,ticks_scale] at h


theorem ticks_rounded (z : Int) (n : Number) :
    Number.NumberFor z scale n ↔ n = (ofTicks z).toNumber :=
  numberFor_iff (Nat.pow_pos (by decide)) (ticks_scale z) n

theorem product_rounded (x y : Int) (n : Number) :
    Number.NumberFor (x*y) (scale*scale) n ↔ n = (ofTicks x * ofTicks y).toNumber :=
  numberFor_iff (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    (ticks_product x y) n

theorem quotient_rounded (x y : Int) (nz : y ≠ 0) (n : Number) :
    Number.QuotientFor x y n ↔ n = (divide (ofTicks x) (ofTicks y) (ticks_nonzero nz)).toNumber := by
  have e := ticks_quotient x y nz
  unfold Number.QuotientFor
  apply numberFor_iff (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr nz))
  by_cases h : y < 0
  · rw [ite_eq_left h,show (y.natAbs:Int) = -y by omega,ofInt_neg,mul_neg,e,ofInt_neg]
  rw [ite_eq_right h,show (y.natAbs:Int) = y by omega,e]

theorem residue_rounded (x y : Int) (nz : y ≠ 0) (n : Number) :
    Number.NumberFor (Number.Arithmetic.residue x y) scale n ↔
    n = (ofTicks x - ofTicks y *
      ofInt (divide (ofTicks x) (ofTicks y) (ticks_nonzero nz)).truncate).toNumber := by
  rw [rational_truncate nz (ticks_quotient x y nz),ticks_rounded,Number.Arithmetic.residue]
  have mul : ∀ k, ofTicks y * ofInt k = ofTicks (y*k) := by
    intro k; rw [ofTicks,boundary_mul,Int.mul_assoc]; rfl
  rw [mul,ticks_sub]

end Ecma262.ValueDomain.Real

namespace Ecma262.ValueDomain
open Number (numerator scale)
set_option exponentiation.threshold 2200

def finite (a : Bool) (m : Magnitude) := Real.ofTicks (numerator a m)

theorem finite_value (a : Bool) (m : Magnitude) :
    mathematical (.number (.finite a m)) = some (finite a m) := rfl

theorem number_add (a b : Bool) (m n : Magnitude) :
    Number.add (.finite a m) (.finite b n) =
      if a ∧ b ∧ m = 0 ∧ n = 0 then .negZero else (finite a m + finite b n).toNumber := by
  have h := (Number.add_iff (.finite a m) (.finite b n) _).mpr rfl
  simp only [Number.AddResult,Real.ticks_rounded] at h
  rw [finite,finite,Real.ticks_add]
  split <;> simp_all

theorem number_subtract (a b : Bool) (m n : Magnitude) :
    Number.subtract (.finite a m) (.finite b n) =
      if a ∧ b = false ∧ m = 0 ∧ n = 0 then .negZero else (finite a m - finite b n).toNumber := by
  have h := (Number.subtract_iff (.finite a m) (.finite b n) _).mpr rfl
  simp only [Number.SubtractResult,Real.ticks_rounded] at h
  rw [finite,finite,Real.ticks_sub]
  split <;> simp_all

/-- The pinned numbered steps of Number::multiply on finite operands. A
zero operand is returned, negated when the other operand is negative.
Otherwise the exact real product is rounded. -/
theorem number_multiply_steps (a b : Bool) (m n : Magnitude) :
    Number.multiplySteps (.finite a m) (.finite b n) =
      if m = 0 then (if b then (Number.finite a m).unaryMinus else .finite a m)
      else if n = 0 then (if a then (Number.finite b n).unaryMinus else .finite b n)
      else (finite a m * finite b n).toNumber := by
  have h := (Number.multiply_steps_iff (.finite a m) (.finite b n) _).mpr rfl
  simp only [Number.MultiplyResult,Real.product_rounded] at h
  unfold finite
  split
  · simp_all
  split <;> simp_all


theorem numerator_ne (s : Bool) (m : Magnitude) (nz : m ≠ 0) : numerator s m ≠ 0 := by
  have h := Number.ticks_positive m nz
  cases s <;> simp [numerator,Number.signed] <;> omega

theorem finite_ne (s : Bool) (m : Magnitude) (nz : m ≠ 0) : finite s m ≠ 0 :=
  Real.ticks_nonzero (numerator_ne s m nz)

theorem number_divide (a b : Bool) (m n : Magnitude) (hm : m ≠ 0) (hn : n ≠ 0) :
    Number.divide (.finite a m) (.finite b n) =
      (Real.divide (finite a m) (finite b n) (finite_ne _ _ hn)).toNumber :=
  (Real.quotient_rounded _ _ (numerator_ne b n hn) _).mp (Number.quotient_equation a b m n hm hn)

open Classical in
theorem number_remainder (a b : Bool) (m n : Magnitude) (hm : m ≠ 0) (hn : n ≠ 0) :
    let q := (Real.divide (finite a m) (finite b n) (finite_ne _ _ hn)).truncate
    let r := finite a m - finite b n * Real.ofInt q
    Number.remainder (.finite a m) (.finite b n) =
      if a ∧ r = 0 then .negZero else r.toNumber := by
  have h := (Number.remainder_iff (.finite a m) (.finite b n) _).mpr rfl
  simp only [Number.RemainderResult,ite_eq_right hn,ite_eq_right hm,
    Real.residue_rounded _ _ (numerator_ne b n hn)] at h
  have r : finite a m - finite b n * Real.ofInt
      (Real.divide (finite a m) (finite b n) (finite_ne _ _ hn)).truncate =
      Real.ofTicks (Number.Arithmetic.residue (numerator a m) (numerator b n)) := by
    unfold finite
    rw [Real.rational_truncate (numerator_ne _ _ hn)
      (Real.ticks_quotient _ _ (numerator_ne _ _ hn))]
    have p (k : Int) : Real.ofTicks (numerator b n) * Real.ofInt k =
        Real.ofTicks (numerator b n * k) := by
      rw [Real.ofTicks,Real.boundary_mul,Int.mul_assoc]; rfl
    rw [p,Real.ticks_sub]; rfl
  have e := congrArg (· = (0:Real)) r
  have z (i : Int) : Real.ofTicks i = 0 ↔ i = 0 := Real.ofTicks_inj
  dsimp only
  simp only [e,z]
  unfold finite
  split
  next p => rw [ite_eq_left p] at h; exact h
  next p => rw [ite_eq_right p] at h; exact h

theorem finite_pos {m : Magnitude} (h : m ≠ 0) : 0 < finite false m := by
  have nonneg : 0 ≤ finite false m := by
    change Real.boundary 0 ≤ Real.boundary (2 * (Number.ticks m : Int))
    rw [Real.boundary_le]
    change (0:Int) ≤ 2 * (Number.ticks m : Int)
    omega
  rcases nonneg with p|e
  · exact p
  exact False.elim (finite_ne _ _ h e.symm)

end Ecma262.ValueDomain
