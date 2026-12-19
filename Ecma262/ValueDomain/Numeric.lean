module

public import Ecma262.Comparison
public import Ecma262.ValueDomain.Real
public import Ecma262.IndexProof.Numeral

@[expose] public section

namespace Ecma262.ValueDomain
open Number
set_option exponentiation.threshold 2200

/-- ℤ has an integer domain. BigInts are represented by the full Int
type, with no bound or implicit rounding. -/
def bigintFor (z : Int) : Numeric := .bigint z

def mathematical : Numeric → Option Real
  | .bigint z => some (.ofInt z)
  | .number (.finite neg m) => some (.ofTicks (signed neg (ticks m)))
  | .number _ => none

def extended : Numeric → Option ExtendedReal
  | .bigint z => some (.finite (.ofInt z))
  | .number (.finite neg m) => some (.finite (.ofTicks (signed neg (ticks m))))
  | .number (.inf neg) => some (.inf neg)
  | .number .nan => none

theorem mathematical_domain (x : Numeric) :
    mathematical x = none ↔ x = .number .nan ∨ ∃ neg, x = .number (.inf neg) := by
  cases x with
  | number n => cases n <;> simp [mathematical]
  | bigint => simp [mathematical]

theorem extended_domain (x : Numeric) :
    extended x = none ↔ x = .number .nan := by
  cases x with
  | number n => cases n <;> simp [extended]
  | bigint => simp [extended]

theorem extended_finite (x : Numeric) (r : Real) :
    extended x = some (.finite r) ↔ mathematical x = some r := by
  cases x with
  | number n => cases n <;> simp [extended,mathematical]
  | bigint => simp [extended,mathematical]

theorem bigint_bijection (x z : Int) :
    mathematical (bigintFor x) = some (.ofInt z) ↔ x = z := by
  simp only [mathematical,bigintFor,Option.some.injEq,Real.ofInt_inj]

theorem signed_zero (neg : Bool) :
    mathematical (.number (.finite neg 0)) = some (.ofInt 0) := by
  have z : ticks 0 = 0 := rfl
  simp [mathematical,z,signed,Real.ofInt]

theorem f_r_number (n : Number) :
    (extended (.number n)).map ExtendedReal.toNumber =
      if n.isNaN then none else some n.canonical := by
  cases n with
  | nan => rfl
  | inf => rfl
  | finite neg m =>
    by_cases h : m = 0
    · subst m
      have z := (extended_finite (.number (.finite neg 0)) _).mpr (signed_zero neg)
      rw [z,Option.map_some,ExtendedReal.toNumber,Real.toNumber_ofInt]
      rfl
    have p := ticks_positive m h
    have s : decide (signed neg (ticks m) < 0) = neg := by
      cases neg <;> simp [signed,p]
    have a : (signed neg (ticks m)).natAbs = ticks m := by cases neg <;> simp [signed]
    simp only [extended,Option.map_some,ExtendedReal.toNumber,Real.toNumber_ofTicks,s,a,
      round_ticks_identity]
    simp [canonical,isZero,h,isNaN]

theorem canonical_extended (n : Number) :
    extended (.number n.canonical) = extended (.number n) := by
  cases n with
  | nan => rfl
  | inf => rfl
  | finite neg m =>
    by_cases h : m = 0
    · subst m
      exact ((extended_finite _ _).mpr (signed_zero false)).trans
        ((extended_finite _ _).mpr (signed_zero neg)).symm
    simp [canonical,isZero,h]

theorem canonical_nan (n : Number) : n.canonical.isNaN = n.isNaN := by
  unfold canonical
  split
  next hz => cases n <;> first | rfl | contradiction
  rfl

theorem sameValueZero_iff (a b : Number) :
    a.sameValueZero b = true ↔ extended (.number a) = extended (.number b) := by
  simp only [sameValueZero,sameValue,decide_eq_true_eq]
  constructor
  · intro h
    rw [← canonical_extended a,← canonical_extended b,h]
  intro h
  have hn : a = .nan ↔ b = .nan := by
    simpa [← h] using (extended_domain (.number a)).symm.trans
      ((congrArg (· = none) h).to_iff.trans (extended_domain (.number b)))
  by_cases e : a = .nan
  · rw [hn.mp e,e]
  have e' := mt hn.mpr e
  have notNaN : ∀ (x : Number), x ≠ .nan → x.isNaN = false := by
    intro x nx; cases x <;> first | rfl | contradiction
  have eq := congrArg (Option.map ExtendedReal.toNumber) h
  simpa only [f_r_number,notNaN a e,notNaN b e',Bool.false_eq_true,ite_false,
    Option.some.injEq] using eq

theorem number_equal_iff (a b : Number) :
    a.equal b = true ↔ ∃ r, extended (.number a) = some r ∧ extended (.number b) = some r := by
  have non : ∀ n : Number, n.isNaN = false ↔ extended (.number n) ≠ none := by
    intro n; cases n <;> simp [extended,isNaN]
  simp only [equal,Bool.and_eq_true,Bool.not_eq_true',non,sameValueZero_iff]
  cases extended (.number a) <;> cases extended (.number b) <;> simp [eq_comm]


theorem number_lt_iff (a b : Number) :
    a.lessThan b = some true ↔
      ∃ x y, extended (.number a) = some x ∧ extended (.number b) = some y ∧ x < y := by
  have lt : ∀ x y : Int, ExtendedReal.finite (.ofTicks x) < .finite (.ofTicks y) ↔ x < y := by
    intro x y
    change Real.ofTicks x < Real.ofTicks y ↔ _
    rw [Real.ofTicks,Real.ofTicks,Real.lt_boundary]
    change 2*x < 2*y ↔ _
    omega
  cases a <;> cases b <;> simp [lessThan,extended,lt] <;>
    first | rfl | change _ ↔ ExtendedReal.lt _ _; simp [ExtendedReal.lt]

theorem ofInt_representable (z : Int) (bound : z.natAbs ≤ 2^53) :
    mathematical (.number (Number.ofInt z)) = some (.ofInt z) := by
  obtain ⟨m,exactTicks⟩ := Index.representable _ bound
  rw [Number.ofInt, ← exactTicks, round_ticks_identity, mathematical, exactTicks,Real.ofInt]
  have s : signed (decide (z < 0)) (z.natAbs * scale) = z * scale := by
    simp only [signed, decide_eq_true_eq, Int.natCast_mul]
    split
    · rw [← Int.neg_mul,show -(z.natAbs:Int) = z by omega]
    · rw [show (z.natAbs:Int) = z by omega]
  rw [s]

theorem integral_value (n : Number) (h : n.isIntegral = true) :
    mathematical (.number n) = some (.ofInt n.intForBits) := by
  cases n with
  | finite sign m =>
    simp only [isIntegral,beq_iff_eq] at h
    have eq : (ticks m / scale) * scale = ticks m :=
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)
    rw [mathematical,intForBits,Real.ofInt]
    have mul : ((ticks m / scale : Nat) : Int) * scale = (ticks m : Int) := by
      rw [← Int.natCast_mul, eq]
    simp only [signed]
    split <;> simp only [Int.neg_mul, mul]
  | _ => contradiction

theorem integral_iff (n : Number) :
    n.isIntegral = true ↔ ∃ z : Int, mathematical (.number n) = some (.ofInt z) := by
  constructor
  · exact fun h => ⟨_,integral_value n h⟩
  rintro ⟨z,h⟩
  cases n with
  | finite sign m =>
    simp only [mathematical,Real.ofInt,Option.some.injEq,Real.ofTicks_inj] at h
    have abs := congrArg Int.natAbs h
    have a : (signed sign (ticks m)).natAbs = ticks m := by cases sign <;> simp [signed]
    rw [a,Int.natAbs_mul,Int.natAbs_natCast] at abs
    simp [isIntegral,abs]
  | _ => contradiction

theorem numberToBigInt_iff (n : Number) (z : Int) :
    numberToBigInt n = .done z ↔ mathematical (.number n) = mathematical (bigintFor z) := by
  rw [numberToBigInt]
  change _ ↔ mathematical (.number n) = some (.ofInt z)
  split
  next h => simp only [Eval.done.injEq,integral_value n h,Option.some.injEq,Real.ofInt_inj]
  next h => exact iff_of_false (by intro h; contradiction) (fun e => h ((integral_iff n).mpr ⟨z,e⟩))

theorem numberToBigInt_error (n : Number) :
    numberToBigInt n = .raise .rangeError ↔
      ¬ ∃ z : Int, mathematical (.number n) = some (.ofInt z) := by
  rw [← integral_iff,numberToBigInt]
  split <;> simp_all



theorem floor_ticks (n : Int) : (Real.ofTicks n).floor = n / scale := by
  change 2*n / (↑scale * 2) = n / ↑scale
  rw [Int.mul_comm 2 n, Int.mul_ediv_mul_of_pos_left _ _ (by decide)]

theorem ceil_neg_ticks (n : Int) : (Real.ofTicks (-n)).ceil = -(n / scale) := by
  have le (z : Int) : (Real.ofTicks (-n)).ceil ≤ z ↔ -(n / scale) ≤ z := by
    rw [Real.ceil_spec,show -(n / scale) ≤ z ↔ -z ≤ n / scale by omega,
        Int.le_ediv_iff_mul_le Real.scale_pos, Int.neg_mul]
    change (Real.ofTicks (-n) < Real.ofInt z ∨ Real.ofTicks (-n) = Real.ofInt z) ↔ _
    rw [Real.ofInt,Real.ofTicks_inj,Real.ofTicks,Real.ofTicks,Real.lt_boundary]
    change (2*(-n) < 2*(z*scale) ∨ -n = z*scale) ↔ _
    omega
  exact Int.le_antisymm ((le _).mpr (Int.le_refl _)) ((le _).mp (Int.le_refl _))

theorem intForBits_truncate (n : Number) (x : Real) (h : mathematical (.number n) = some x) :
    n.intForBits = x.truncate := by
  cases n with
  | finite sign m =>
    cases h
    cases sign
    · change ((ticks m / scale : Nat) : Int) = (Real.ofTicks (ticks m)).truncate
      have pos : ¬ (Real.ofTicks (ticks m)).halves < 0 := by
        change ¬ 2*↑(ticks m) < (0:Int)
        omega
      rw [Real.truncate,ite_eq_right pos,floor_ticks]
      rfl
    · change -((ticks m / scale : Nat) : Int) = (Real.ofTicks (-↑(ticks m))).truncate
      by_cases z : m = 0
      · subst m; rfl
      have neg : (Real.ofTicks (-↑(ticks m))).halves < 0 := by
        have := ticks_positive m z
        change 2*(-↑(ticks m)) < (0:Int)
        omega
      rw [Real.truncate,ite_eq_left neg,ceil_neg_ticks]
      rfl
  | _ => contradiction

def value : Numeric → Value
  | .number n => .number n
  | .bigint z => .bigint z

theorem numericLess_none (a b : Numeric) :
    numericLess a b = none ↔ extended a = none ∨ extended b = none := by
  cases a <;> cases b
  · rename_i x y; cases x <;> cases y <;> simp [numericLess,extended,lessThan]
  · cases ‹Number› <;> simp [numericLess,extended]
  · cases ‹Number› <;> simp [numericLess,extended]
  simp [numericLess,extended]

theorem numericLess_iff (a b : Numeric) :
    numericLess a b = some true ↔
      ∃ x y, extended a = some x ∧ extended b = some y ∧ x < y := by
  have lt : ∀ x y : Int, ExtendedReal.finite (.ofTicks x) < .finite (.ofTicks y) ↔ x < y := by
    intro x y
    change Real.ofTicks x < Real.ofTicks y ↔ _
    rw [Real.ofTicks,Real.ofTicks,Real.lt_boundary]
    change 2*x < 2*y ↔ _
    omega
  have mul : ∀ x y : Int, x*scale < y*scale ↔ x < y := fun _ _ =>
    ⟨fun h => Int.lt_of_mul_lt_mul_right h (Int.le_of_lt Real.scale_pos),
      fun h => Int.mul_lt_mul_of_pos_right h Real.scale_pos⟩
  cases a <;> cases b
  · exact number_lt_iff _ _
  · cases ‹Number› <;> simp [numericLess,extended,Real.ofInt,lt]
    rfl
  · cases ‹Number› <;> simp [numericLess,extended,Real.ofInt,lt]
    change _ ↔ ExtendedReal.lt _ _
    simp [ExtendedReal.lt]
  · simp [numericLess, BigInt.lessThan,extended,Real.ofInt,lt,mul]

theorem numeric_loose_iff (cfg : RealmOptions) (a b : Numeric) :
    isLooselyEqual cfg (value a) (value b) = .done true ↔
      ∃ r, extended a = some r ∧ extended b = some r := by
  have pureEq : ∀ x : Bool, pure x = Eval.done x := fun _ => rfl
  cases a <;> cases b
  · change Eval.done (Number.equal _ _) = Eval.done true ↔ _
    rw [Eval.done.injEq, number_equal_iff]
  · cases ‹Number› <;> simp [pureEq,isLooselyEqual, value, loosePrimitives,booleanToNumber,
      Value.isStrictlyEqual,Value.sameValue,extended,Real.ofInt,Real.ofTicks_inj,eq_comm]
  · cases ‹Number› <;> simp [pureEq,isLooselyEqual, value, loosePrimitives,booleanToNumber,
      Value.isStrictlyEqual,Value.sameValue,extended,Real.ofInt,Real.ofTicks_inj,eq_comm]
  · simp [pureEq,isLooselyEqual,value,loosePrimitives,booleanToNumber,Value.isStrictlyEqual,
      Value.sameValue,extended,Real.ofInt_inj,eq_comm]

end Ecma262.ValueDomain
