module

public import Ecma262.Runtime.FormattingProof.Minimization

@[expose] public section

namespace Ecma262.Runtime.NumberFormat
set_option exponentiation.threshold 4096

/-- The toFixed minimization with the common denominator
10^f × 2^1074 removed. Rivals range over *all* mathematical integers. -/
def FixedChoice (m : Magnitude) (f : Nat) (z : Int) : Prop :=
  let x := (Number.ticks m * 10^f : Nat)
  let error := fun a : Int => ((x : Int) - a * Number.scale).natAbs
  ∀ other : Int, error z ≤ error other ∧ (error z = error other → other ≤ z)

theorem fixed_choice (m : Magnitude) (f : Nat) : FixedChoice m f (fixedInteger m f) := by
  unfold FixedChoice
  intro x error other
  have positive : 0 < Number.scale := by decide
  by_cases neg : other < 0
  · have zero := fixed_nearest m f 0
    simp only [preferred,distance,Nat.zero_mul] at zero
    have nonpos := Int.mul_neg_of_neg_of_pos neg
      (show (0 : Int) < Number.scale by omega)
    unfold error x
    rw [← Int.natCast_mul]
    omega
  · have ok := fixed_nearest m f other.toNat
    have tied := fun eq => Nat.le_of_mul_le_mul_right (ok.2 eq) positive
    unfold distance at tied
    unfold preferred distance at ok
    unfold error x
    rw [← Int.natCast_mul,show other * Number.scale = ((other.toNat * Number.scale : Nat) : Int)
      by rw [Int.natCast_mul,Int.toNat_of_nonneg (by omega)]]
    omega

theorem fixed_iff (m : Magnitude) (f : Nat) (z : Int) :
    FixedChoice m f z ↔ z = fixedInteger m f := by
  constructor
  · intro h
    have x := h (fixedInteger m f)
    have y := fixed_choice m f z
    have same := Nat.le_antisymm x.1 y.1
    exact Int.le_antisymm (y.2 same.symm) (x.2 same)
  · rintro rfl
    exact fixed_choice _ _

/-- Exactly f+1 significant digits without leading zeroes. -/
def Decimal.Valid (a : Decimal) (f : Nat) : Prop :=
  10^f ≤ a.coefficient ∧ a.coefficient < 10^(f+1)

/-- With 1074 + f + j decimal places as a common scale, the value
s × 10^(e-f) has this integer numerator whenever 0 ≤ e + 1074 + j. -/
def Decimal.numerator (a : Decimal) (j : Nat) :=
  a.coefficient * 10^(a.exponent + 1074 + j).toNat

/-- The exact minimum and larger-value tie break shared by the specified
precision paths of toPrecision and toExponential. The lower bounds on j
clear all negative powers, including arbitrarily small rival exponents. -/
def SignificantChoice (m : Magnitude) (f : Nat) (a : Decimal) : Prop :=
  a.Valid f ∧ ∀ b : Decimal, b.Valid f → ∀ j : Nat, 0 ≤ a.exponent + 1074 + j →
    0 ≤ b.exponent + 1074 + j →
    preferred (scaled m * 10^f * 10^j) (a.numerator j) (b.numerator j)

theorem Decimal.extend (a : Decimal) (j : Nat) (h : -1074 ≤ a.exponent) :
    a.numerator j = gridValue a * 10^j := by
  unfold Decimal.numerator gridValue
  rw [show (a.exponent + 1074 + j).toNat = (a.exponent + 1074).toNat + j by omega,
    Nat.pow_add,Nat.mul_assoc]

theorem significant_choice (m : Magnitude) (positive : m ≠ 0) (f : Nat) :
    SignificantChoice m f (significant m f) := by
  obtain ⟨low,high,nonneg,normalized⟩ := significant_normalized m positive f
  refine ⟨⟨low,high⟩,?_⟩
  intro b ok j _ _
  obtain ⟨lo,hi⟩ := scaled_bounds m positive
  have bounds := decade_bounds (scaled m) 0 11 lo (by simpa using hi)
  obtain ⟨lower,upper⟩ := quotient_bounds _ _ f bounds.1 bounds.2
  rw [Decimal.extend _ j nonneg,normalized]
  unfold Decimal.numerator
  exact nearest_preferred _ _ _ _ (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    (decimal_gap _ _ _ _ _ j lower upper ok.1 ok.2)

theorem Decimal.Valid.band {a : Decimal} (ok : a.Valid f) (j : Nat) :
    let k := f + (a.exponent + 1074 + j).toNat
    10^k ≤ a.numerator j ∧ a.numerator j < 10^(k+1) := by
  unfold numerator
  dsimp only
  rw [Nat.pow_add,show f + (a.exponent + 1074 + j).toNat + 1 =
    f+1 + (a.exponent + 1074 + j).toNat by omega,Nat.pow_add]
  exact ⟨Nat.mul_le_mul_right _ ok.1,Nat.mul_lt_mul_of_pos_right ok.2 (Nat.pow_pos (by decide))⟩

theorem Decimal.Valid.unique {a b : Decimal} {j : Nat} (ha : a.Valid f) (hb : b.Valid f)
    (left : 0 ≤ a.exponent + 1074 + j) (right : 0 ≤ b.exponent + 1074 + j)
    (same : a.numerator j = b.numerator j) : a = b := by
  obtain ⟨alo,ahi⟩ := ha.band j
  obtain ⟨blo,bhi⟩ := hb.band j
  rw [same] at alo ahi
  have ab := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp (Nat.lt_of_le_of_lt alo bhi)
  have ba := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp (Nat.lt_of_le_of_lt blo ahi)
  have exponent : a.exponent = b.exponent := by omega
  unfold numerator at same
  rw [exponent] at same
  have eq := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 10)) same
  cases a; cases b; simp only [Decimal.mk.injEq]; exact ⟨eq,exponent⟩

theorem SignificantChoice.unique (ha : SignificantChoice m f a) (hb : SignificantChoice m f b) :
    a = b := by
  let j := a.exponent.natAbs + b.exponent.natAbs
  have left : 0 ≤ a.exponent + 1074 + j := by unfold j; omega
  have right : 0 ≤ b.exponent + 1074 + j := by unfold j; omega
  have ab := ha.2 b hb.1 j left right
  have ba := hb.2 a ha.1 j right left
  unfold preferred at ab ba
  exact ha.1.unique hb.1 left right (by omega)

theorem significant_iff (m : Magnitude) (positive : m ≠ 0) (f : Nat) (a : Decimal) :
    SignificantChoice m f a ↔ a = significant m f := by
  constructor
  · exact fun h => h.unique (significant_choice m positive f)
  · rintro rfl
    exact significant_choice _ positive _

end Ecma262.Runtime.NumberFormat
