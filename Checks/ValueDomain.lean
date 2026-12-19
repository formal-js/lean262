import Ecma262.ValueDomain.Interval
import Ecma262.ValueDomain.Time
import Ecma262.ValueDomain.Logarithm

namespace Checks.ValueDomain
open Ecma262 Ecma262.ValueDomain

example (v : Value) : construct (components v).1 (components v).2 = v :=
  construct_components v

example : Cardinality {v : Value // v.kind = .undefined} 1 := undefinedCount
example : Cardinality {v : Value // v.kind = .null} 1 := nullCount
example : Cardinality {v : Value // v.kind = .boolean} 2 := booleanCount
example : Cardinality Number 18437736874454810627 := Count.number
example : Cardinality {x : Number // x.isFinite = true} 18437736874454810624 :=
  Count.finiteNumbers
example : Cardinality {x : Number // Count.normal x} 18428729675200069632 := Count.normals
example : Cardinality {x : Number // Count.subnormal x} 9007199254740990 := Count.subnormals
example : Cardinality {b : Fin (2^64) //
    Buffer.Format.binary64.decode b.val = .nan} 9007199254740990 := Count.nanPatterns

example (s : Units) (h : s.length < 2^53-1) :
    ∃ x : JSString, x.val = 0xD800 :: s := (string_iff _).mpr (by simp; omega)

example (z : Int) (bound : z.natAbs ≤ 2^53) :
    numberToBigInt (.ofInt z) = .done z :=
  (numberToBigInt_iff ..).mpr (ofInt_representable z bound)

example (cfg : RealmOptions) (z : Int) (bound : z.natAbs ≤ 2^53) :
    isLooselyEqual cfg (.number (.ofInt z)) (.bigint z) = .done true := by
  exact (numeric_loose_iff cfg (.number (.ofInt z)) (.bigint z)).mpr
    ⟨_,(extended_finite _ _).mpr (ofInt_representable z bound),rfl⟩

example (z : Int) (n : Number) : Value.sameValue (.number n) (.bigint z) = false := by
  simp [Value.sameValue]

example : mathematical (.number .nan) = none ∧ extended (.number .nan) = none := ⟨rfl,rfl⟩
example (s : Bool) : mathematical (.number (.inf s)) = none ∧
    extended (.number (.inf s)) = some (.inf s) := ⟨rfl,rfl⟩

example : (Real.boundary (-1)).toNumber = .negZero := by decide
example : (Real.boundary 1).toNumber = .zero := by decide
example : (Real.boundary 3).toNumber = .finite false 2 := by decide
example : (Real.boundary 5).toNumber = .finite false 2 := by decide

example : (Real.ofInt (2^1024)).toNumber = .inf false := by
  rw [Real.toNumber_ofInt]
  set_option exponentiation.threshold 2200 in
    set_option maxRecDepth 5000 in decide

example (t : Memory.Waiters.Time) : (fromTime t).toNumber = t.toNumber := fromTime_toNumber t

example : (Value.number .negZero).sameValue (.number .zero) = false ∧
    (Value.number .negZero).sameValueZero (.number .zero) = true ∧
    (Value.number .negZero).isStrictlyEqual (.number .zero) = true := by decide

example : (Value.number .nan).sameValue (.number .nan) = true ∧
    (Value.number .nan).sameValueZero (.number .nan) = true ∧
    (Value.number .nan).isStrictlyEqual (.number .nan) = false := by decide

example : ¬ Interval.number.contains .zero .inclusive (.inf false) .inclusive .negZero :=
  Interval.zero_lower.2

example (x y : Number) : ¬ Interval.number.contains x .inclusive y .inclusive .nan :=
  Interval.nan_excluded _ _ _ _


example (x y : Real) (nz : y ≠ 0) :
    Real.modulo x y nz = x - Real.ofInt (x.divide y nz).floor*y := Real.modulo_eq x y nz

example (x y : Real) (nz : y ≠ 0) : x.divide y nz * y = x := Real.divide_mul x y nz

example (x y z : Real) : (x+y)*z = x*z + y*z := Real.add_mul ..

example (x : Real) (h : Real.ofInt 1 ≠ 0) :
    Real.ofInt x.floor = x - x.modulo (Real.ofInt 1) h := Real.floor_modulo x h

example : Real.modulo (.ofInt (-7)) (.ofInt 3) (Real.ofInt_nonzero (by decide)) = .ofInt 2 := by
  apply Real.modulo_unique
  have pos (i : Int) (h : 0 < i) : 0 < Real.ofInt i := (Real.ofInt_lt _ _).mpr h
  refine ⟨.inl ⟨pos 3 (by decide),.inl (pos 2 (by decide))⟩,?_, -3,?_⟩
  · rw [Real.abs_nonnegative (.inl (pos 2 (by decide))),Real.abs_nonnegative (.inl (pos 3 (by decide)))]
    exact (Real.ofInt_lt _ _).mpr (by decide)
  · rw [← Real.ofInt_sub,Real.multiple_ofInt]; rfl

example : Real.modulo (.ofInt 7) (.ofInt (-3)) (Real.ofInt_nonzero (by decide)) = .ofInt (-2) := by
  apply Real.modulo_unique
  have neg (i : Int) (h : i < 0) : Real.ofInt i < 0 := (Real.ofInt_lt _ _).mpr h
  refine ⟨.inr ⟨neg (-3) (by decide),.inl (neg (-2) (by decide))⟩,?_, -3,?_⟩
  · rw [Real.abs_negative (neg (-2) (by decide)),Real.abs_negative (neg (-3) (by decide)),Real.neg_lt]
    exact (Real.ofInt_lt _ _).mpr (by decide)
  · rw [← Real.ofInt_sub,Real.multiple_ofInt]; rfl

example : BigInt.remainder (-7) 3 = .ok (-1) := by rfl
example : BigInt.remainder 7 (-3) = .ok 1 := by rfl

example (s : Bool) : ExtendedReal.add (.inf s) (.inf (!s)) = none :=
  (ExtendedReal.add_undefined ..).mpr ⟨s,rfl,rfl⟩

example (s : Bool) : ExtendedReal.mul (.finite 0) (.inf s) = none :=
  (ExtendedReal.mul_undefined ..).mpr (.inr ⟨s,rfl,rfl⟩)

example (x : ExtendedReal) : x.divide (.finite 0) = none :=
  (ExtendedReal.divide_undefined ..).mpr (.inl rfl)


example (x y : Real) (p : 0 < x) (q : 0 < y) :
    Real.ln (x*y) (Real.mul_pos p q) = Real.ln x p + Real.ln y q := Real.ln_product p q

example (x y : Real) (p : 0 < x) (q : 0 < y) :
    x-y ≤ (x.ln p - y.ln q)*x ∧ (x.ln p - y.ln q)*y ≤ x-y :=
  Real.ln_difference_bounds p q

example (n : Nat) : Real.log2 (Real.ofInt (2^n)) ((Real.ofInt_lt 0 _).mpr
    (Int.pow_pos (by decide))) = Real.ofInt n :=
  Real.logBase_power 2 (by decide) n

example (n : Nat) : Real.log10 (Real.ofInt (10^n)) ((Real.ofInt_lt 0 _).mpr
    (Int.pow_pos (by decide))) = Real.ofInt n :=
  Real.logBase_power 10 (by decide) n

example : Real.ln 1 Real.zero_lt_one = 0 := Real.ln_one

end Checks.ValueDomain
