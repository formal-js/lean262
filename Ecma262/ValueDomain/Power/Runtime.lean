module

public import Ecma262.ValueDomain.Power.Integer
public import Ecma262.ValueDomain.Sqrt.Implementation
public import Ecma262.ExponentiationProof

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.ValueDomain.Power
open Number.Power
open scoped Real.Algebra
set_option exponentiation.threshold 2200

/-- Exact mathematical argument to the implementation-approximated
branch. This value describes the recommended ideal. ECMA-262 does not
require an implementation to return its correctly rounded image. -/
def Ideal (base exponent : Number) (z : Real) : Prop :=
  ∃ a b, mathematical (.number base) = some a ∧ mathematical (.number exponent) = some b ∧
    ∃ h : Real.PowerDomain a b, z = Real.powerIdeal a b h

theorem Ideal.unique {x y : Number} {z w : Real} (p : Ideal x y z) (q : Ideal x y w) : z = w := by
  obtain ⟨a,b,xa,yb,h,rfl⟩ := p
  obtain ⟨c,d,xc,yd,g,rfl⟩ := q
  cases Option.some.inj (xa.symm.trans xc)
  cases Option.some.inj (yb.symm.trans yd)
  rfl

theorem Ideal.nonzero {x y : Number} {z : Real} (p : Ideal x y z) : z ≠ 0 := by
  obtain ⟨a,b,_,_,h,rfl⟩ := p
  exact Real.powerIdeal_nonzero h

theorem integral {y : Number} {b : Real} (v : mathematical (.number y) = some b) :
    Integral y ↔ ∃ i : Int, b = Real.ofInt i := by
  rw [← Number.Power.integral_iff,ValueDomain.integral_iff]
  simp only [v,Option.some.injEq]

theorem odd {y : Number} {b : Real} (v : mathematical (.number y) = some b) :
    OddIntegral y ↔ ∃ i : Int, b = Real.ofInt i ∧ i % 2 = 1 := by
  cases y with
  | nan | inf => contradiction
  | finite s m =>
    rw [← odd_iff,Bool.and_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨int,p⟩
      have e := integral_value (.finite s m) int
      refine ⟨_,Option.some.inj (v.symm.trans e),?_⟩
      cases s <;> simp only [Number.intForBits,Number.signed,ite_true,Bool.false_eq_true,ite_false] <;> omega
    rintro ⟨i,eq,ht⟩
    have int := (ValueDomain.integral_iff _).mpr ⟨i,v.trans (congrArg some eq)⟩
    have e := integral_value _ int
    have k : (Number.finite s m).intForBits = i :=
      Real.ofInt_inj.mp ((Option.some.inj (e.symm.trans v)).trans eq)
    refine ⟨int,?_⟩
    rw [← k] at ht
    cases s <;> simp only [Number.intForBits,Number.signed,ite_true,Bool.false_eq_true,ite_false] at ht <;>
      omega

private theorem zero_iff (s : Bool) (m : Magnitude) : finite s m = 0 ↔ m = 0 := by
  constructor
  · intro h
    exact Classical.byContradiction (fun ne => finite_ne s m ne h)
  rintro rfl
  exact Option.some.inj (signed_zero s)

private theorem positive_iff (s : Bool) (m : Magnitude) :
    0 < finite s m ↔ 0 < Number.signed s (Number.ticks m) := by
  change Real.boundary 0 < Real.boundary (2*Number.signed s (Number.ticks m)) ↔ _
  rw [Real.boundary_order]
  omega

theorem eligible_iff {x y : Number} {a b : Real}
    (px : mathematical (.number x) = some a) (py : mathematical (.number y) = some b) :
    Eligible x y ↔ Real.PowerDomain a b := by
  cases x with
  | nan | inf => contradiction
  | finite s m =>
    cases y with
    | nan | inf => contradiction
    | finite t n =>
      cases px; cases py
      change Eligible (.finite s m) (.finite t n) ↔ Real.PowerDomain (finite s m) (finite t n)
      simp only [Eligible,Real.PowerDomain,ne_eq,zero_iff,positive_iff,integral (finite_value t n)]

theorem eligible_exists (x y : Number) : Eligible x y ↔ ∃ z, Ideal x y z := by
  constructor
  · intro h
    cases x with
    | nan | inf => contradiction
    | finite s m =>
      cases y with
      | nan | inf => contradiction
      | finite t n =>
        have g := (eligible_iff (finite_value s m) (finite_value t n)).mp h
        exact ⟨_,_,_,finite_value _ _,finite_value _ _,g,rfl⟩
  rintro ⟨_,_,_,px,py,h,_⟩
  exact (eligible_iff px py).mpr h

theorem request_ideal (x y u v : Number) :
    x.exponentiate y = .approximate u v ↔ (∃ z, Ideal x y z) ∧ x = u ∧ y = v := by
  rw [request_iff,eligible_exists]

theorem Ideal.negative_iff {x y : Number} {z : Real} (h : Ideal x y z) :
    z < 0 ↔ x.lessThan .zero = some true ∧ OddIntegral y := by
  obtain ⟨a,b,px,py,d,rfl⟩ := h
  have neg : x.lessThan .zero = some true ↔ a < 0 := by
    rw [number_lt_iff]
    have f := (extended_finite ..).mpr px
    have g : extended (.number .zero) = some (.finite 0) :=
      (extended_finite ..).mpr (signed_zero false)
    simp only [f,g,Option.some.injEq]
    constructor
    · rintro ⟨_,_,rfl,rfl,h⟩; exact h
    exact fun h => ⟨_,_,rfl,rfl,h⟩
  rw [neg,odd py]
  rcases d.2.2 with p|⟨i,e⟩
  · rw [Real.powerIdeal_positive d p]
    exact iff_of_false
      (fun g => Real.lt_irrefl _ (Real.lt_trans (Real.positivePower_pos ..) g))
      (fun ⟨g,_⟩ => Real.lt_irrefl _ (Real.lt_trans p g))
  rw [Real.powerIdeal_integral d e,Real.integerPower_negative_iff]
  have same (j : Int) : b = Real.ofInt j ↔ i = j := by rw [e,Real.ofInt_inj]
  simp only [same,exists_eq_left']


theorem Ideal.integer_exponent {x y : Number} {z a : Real} {n : Int} (h : Ideal x y z)
    (px : mathematical (.number x) = some a) (py : mathematical (.number y) = some (.ofInt n)) :
    ∃ nz : a ≠ 0, z = Real.integerPower a n nz := by
  obtain ⟨u,v,p,q,d,rfl⟩ := h
  cases Option.some.inj (px.symm.trans p)
  have e := Option.some.inj (q.symm.trans py)
  exact ⟨_,Real.powerIdeal_integral d e⟩

theorem Ideal.natural_exponent {x y : Number} {z a : Real} {n : Nat} (h : Ideal x y z)
    (px : mathematical (.number x) = some a) (py : mathematical (.number y) = some (.ofInt n)) :
    z = a^n := by
  obtain ⟨nz,e⟩ := h.integer_exponent px py
  exact e.trans (Real.integerPower_nat nz n)

/-- Every concrete implementation choice has this form. The first
alternative is an exact result of the special-case steps. The second
retains the implementation's result and identifies its unique ideal. -/
theorem implementation (f : Number.Power.Policy) (x y n : Number) :
    Number.Power.result f x y = n ↔
      x.exponentiate y = .exact n ∨
        ((∃ z, Ideal x y z) ∧ f x y = n) := by
  rw [Number.Power.result,← Number.Power.all_cases]
  cases h : x.exponentiate y with
  | exact v =>
    have none : ¬∃ z, Ideal x y z := fun g =>
      by have gg := (request_ideal x y x y).mpr ⟨g,rfl,rfl⟩; rw [h] at gg; contradiction
    simp [none,Number.Power.resolve]
  | approximate a b =>
    obtain ⟨g,rfl,rfl⟩ := (request_ideal ..).mp h
    simp [g,Number.Power.resolve]

theorem bigint_iff (x y z : Int) :
    BigInt.exponentiate x y = .ok z ↔
      0 ≤ y ∧ Real.ofInt z = (Real.ofInt x)^y.toNat := by
  rw [← Real.ofInt_pow,Real.ofInt_inj,BigInt.power_value]

open Ecma262.Runtime in
theorem runtime_ideal {x y : Number} {z : Real} (h : Ideal x y z)
    (r : Realm) (extra : List Value) :
    binaryResult r (.number x) .pow (.number y) = .done (.number (r.power x y)) ∧
    mathMethod r .pow (.number x :: .number y :: extra) = .done (.number (r.power x y)) := by
  have e := Runtime.Power.same_number_result r x y extra
  rwa [Number.Power.result_of_eligible _ _ ((eligible_exists _ _).mpr ⟨_,h⟩)] at e

open Ecma262.Runtime in
theorem runtime_exact {x y n : Number} (h : x.exponentiate y = .exact n)
    (r : Realm) (extra : List Value) :
    binaryResult r (.number x) .pow (.number y) = .done (.number n) ∧
    mathMethod r .pow (.number x :: .number y :: extra) = .done (.number n) := by
  have e := Runtime.Power.same_number_result r x y extra
  rwa [(implementation r.power x y n).mpr (.inl h)] at e

end Ecma262.ValueDomain.Power
