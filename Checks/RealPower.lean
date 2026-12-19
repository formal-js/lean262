import Ecma262.ValueDomain.Power.Constants
import Ecma262.ValueDomain.Power.Functions
import Ecma262.ValueDomain.Power.Intervals

namespace Checks.RealPower
open Ecma262 Ecma262.ValueDomain Ecma262.Runtime
open scoped Ecma262.ValueDomain.Real.Algebra
set_option exponentiation.threshold 2200

example (x : Real) : Real.positivePower Real.e x Real.e_positive = x.exp :=
  Real.e_positivePower x

example (x y : Real) (px : 0 < x) (py : 0 < y) :
    Real.positivePower x (Real.divide (Real.ofInt (1:Nat)) (Real.ofInt (2:Nat)) (Real.ofInt_nonzero (by decide))) px = y ↔
      y^2 = x := by
  simpa only [show x^1 = x by grind only] using Real.positivePower_rational px py 1 2 (by decide)

example : Real.integerPower (Real.ofInt (-2)) (3:Nat) (Real.ofInt_nonzero (by decide)) =
    Real.ofInt (-8) := by
  rw [Real.integerPower_nat _ 3,← Real.ofInt_pow]; rfl

example : BigInt.exponentiate 0 0 = .ok 1 := by rfl

example (x y z : Int) (h : BigInt.exponentiate x y = .ok z) :
    Real.ofInt z = (Real.ofInt x)^y.toNat := ((Power.bigint_iff ..).mp h).2

example (r : Realm) :
    binaryResult r (.number .nan) .pow (.number .negZero) = .done (.number .one) ∧
    mathMethod r .pow [.number .nan,.number .negZero] = .done (.number .one) :=
  Power.runtime_exact (by decide +kernel) r []

private def negTwo := Number.finite true 0x4000000000000000
private def three := Number.finite false 0x4008000000000000
private def half := Number.finite false 0x3fe0000000000000

example (r : Realm) :
    mathMethod r .pow [.number negTwo,.number half] = .done (.number .nan) :=
  (Power.runtime_exact (x := negTwo) (y := half) (n := .nan) (by decide +kernel) r []).2

example : Power.Ideal negTwo three (Real.ofInt (-8)) := by
  have run : negTwo.exponentiate three = .approximate negTwo three := by decide +kernel
  obtain ⟨z,h⟩ := ((Power.request_ideal ..).mp run).1
  have x : mathematical (.number negTwo) = some (Real.ofInt (-2)) := by
    rw [show negTwo = Number.ofInt (-2) by decide +kernel];exact ofInt_representable _ (by decide)
  have y : mathematical (.number three) = some (Real.ofInt (3:Nat)) := by
    rw [show three = Number.ofInt (3:Nat) by decide +kernel];exact ofInt_representable _ (by decide)
  have e := h.natural_exponent x y
  rw [← Real.ofInt_pow] at e
  exact e ▸ h

example (r : Realm) (x y : Number) (z : Real) (h : Power.Ideal x y z) :
    mathMethod r .pow [.number x,.number y] = .done (.number (r.power x y)) :=
  (Power.runtime_ideal h r []).2

example (c : Math.Constant) :
    Math.constantProperty c = ⟨.data (.number (Constants.realValue c).toNumber) false,false,false⟩ :=
  Constants.property c

example : mathConstants = Constants.bindings := Constants.table

example : (Real.ofInt (-8)).cbrt = Real.ofInt (-2) := by
  apply Real.cbrt_unique
  rw [← Real.ofInt_pow]; rfl

example (xs : List Power.Term) :
    Power.hypot xs * Power.hypot xs * Real.ofInt ((Number.scale*Number.scale:Nat):Int) =
      Real.ofInt (↑((xs.map Power.squaredTicks).sum):Int) := (Power.hypot_exact xs).2

example (x : Real) : x.asinh.sinh = x := Real.sinh_asinh _

example (x : Real) (p : 1 ≤ x) : (x.acosh p).cosh = x := Real.cosh_acosh _ p

example (x : Real) (l : -1 < x) (u : x < 1) : (x.atanh l u).tanh = x :=
  Real.tanh_atanh _ l u

example (n : Number) (req : Math.Request) (h : Math.decideUnary .log1p n = .external req) :
    ∃ z, Functions.Target .log1p n z := Functions.delegated rfl h

example (arg : Number) : ¬ (MathInput.unary .acos arg).allowed .negZero := by
  rw [Angles.acos_allowed]
  exact fun h => (show ¬Interval.number.bound .inclusive .zero .negZero from by
    rintro (h|⟨_,e⟩)
    · exact Interval.zeros_ordered.2 h
    contradiction) h.2.1

example (p : MathPolicy) (x y : Number) (h : p.resolve (.atan2 y x) ≠ .nan) :
    ∃ v, mathematical (.number (p.resolve (.atan2 y x))) = some v ∧ -Real.pi ≤ v ∧ v ≤ Real.pi :=
  Angles.returned p (.atan2 y x) h

example : (-Real.Circle.quarterLength).toNumber = .finite true 0x3ff921fb54442d18 :=
  Angles.rounded_neg.2

end Checks.RealPower
