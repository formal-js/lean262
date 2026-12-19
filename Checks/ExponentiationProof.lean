import Ecma262.ExponentiationProof

namespace Checks.ExponentiationProof
open Ecma262 Ecma262.Number Ecma262.Number.Power Ecma262.Runtime

set_option maxRecDepth 4096
set_option exponentiation.threshold 2200

theorem exponent_precedes_base (x : Number) (s : Bool) :
    x.exponentiate .nan = .exact .nan ∧
    x.exponentiate (.finite s 0) = .exact one ∧
    nan.exponentiate (.finite s 0) = .exact one := ⟨(exponent_priority x s).1,(exponent_priority x s).2,(exponent_priority nan s).2⟩

/-- ECMAScript retains these historical differences from IEEE 754. -/
theorem unit_bases (s t : Bool) :
    (finite s 0x3ff0000000000000).exponentiate (.inf t) = .exact .nan ∧
    one.exponentiate .nan = .exact .nan := by cases t <;> exact ⟨rfl,rfl⟩

theorem magnitude_sides (s : Bool) :
    (finite s 0x3fefffffffffffff).exponentiate (.inf false) = .exact zero ∧
    (finite s 0x3fefffffffffffff).exponentiate (.inf true) = .exact (.inf false) ∧
    (finite s 0x3ff0000000000001).exponentiate (.inf false) = .exact (.inf false) ∧
    (finite s 0x3ff0000000000001).exponentiate (.inf true) = .exact zero :=
  ⟨rfl,rfl,rfl,rfl⟩

def lastOdd (s : Bool) := finite s 0x433fffffffffffff
def firstWide (s : Bool) := finite s 0x4340000000000000

theorem odd_boundary (s : Bool) :
    OddIntegral (lastOdd s) ∧ ¬ OddIntegral (firstWide s) ∧
    Integral (firstWide s) := by
  have wide := large_even s 0x4340000000000000 (by decide)
  exact ⟨⟨2^52-1,by decide⟩,wide.2,wide.1⟩

theorem signed_exceptions :
    negZero.exponentiate (lastOdd false) = .exact negZero ∧
    negZero.exponentiate (lastOdd true) = .exact (.inf true) ∧
    (inf true).exponentiate (lastOdd false) = .exact (.inf true) ∧
    (inf true).exponentiate (lastOdd true) = .exact negZero ∧
    negZero.exponentiate (firstWide false) = .exact zero ∧
    negZero.exponentiate (firstWide true) = .exact (.inf false) ∧
    (inf true).exponentiate (firstWide false) = .exact (.inf false) ∧
    (inf true).exponentiate (firstWide true) = .exact zero := by decide +kernel

theorem fractional (s : Bool) :
    ¬ Integral (.finite s 1) ∧
    one.unaryMinus.exponentiate (.finite s 1) = .exact .nan ∧
    one.exponentiate (.finite s 1) = .approximate one (.finite s 1) :=
  ⟨fraction_not_integral s 1 (by decide) (by decide),rfl,rfl⟩

theorem unlimited_bigint (r : Realm) :
    binaryResult r (.bigint 0) .pow (.bigint 0) = .done (.bigint 1) ∧
    binaryResult r (.bigint (-3)) .pow (.bigint 1001) = .done (.bigint (-(3^1001))) ∧
    binaryResult r (.bigint 0) .pow (.bigint (-1)) = .raise .rangeError ∧
    binaryResult r (.number zero) .pow (.bigint (-1)) = .raise .typeError ∧
    mathMethod r .pow [.bigint 0,.bigint 0] = .raise .typeError :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem coerce_both (r : Realm) (id : SymbolId) :
    mathMethod r .pow [.number .nan,.symbol id] = .raise .typeError ∧
    mathMethod r .pow [.number .nan,.bigint 0] = .raise .typeError ∧
    mathMethod r .pow [.undefined,.null,.symbol id] = .done (.number one) ∧
    binaryResult r (.boolean true) .pow .undefined = .done (.number .nan) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem one_to_one (r : Realm) :
    binaryResult r (.number one) .pow (.number one) = .done (.number (r.power one one)) ∧
    mathMethod r .pow [.number one,.number one] = .done (.number (r.power one one)) := by
  have ok : Eligible one one := by
    change (0x3ff0000000000000 : Magnitude) ≠ 0 ∧
      (0x3ff0000000000000 : Magnitude) ≠ 0 ∧ _
    exact ⟨by decide,by decide,.inl (by decide)⟩
  have both := Runtime.Power.same_number_result r one one []
  rwa [result_of_eligible one one ok] at both

end Checks.ExponentiationProof
