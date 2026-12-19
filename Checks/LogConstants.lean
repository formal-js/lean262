import Ecma262.ValueDomain.LogConstants
import Ecma262.Runtime.MathMethods

namespace Checks.LogConstants
open Ecma262 Ecma262.ValueDomain Ecma262.Runtime
open Ecma262.ValueDomain.LogConstants

example : (Real.ln (Real.ofInt 2) two).toNumber = .finite false 0x3fe62e42fefa39ef :=
  ln2.symm

example : (Real.ln (Real.ofInt 10) ten).toNumber = .finite false 0x40026bb1bbb55516 :=
  ln10.symm

example : (Real.log2 Real.e Real.e_positive).toNumber = .finite false 0x3ff71547652b82fe :=
  log2e.symm

example : (Real.log10 Real.e Real.e_positive).toNumber = .finite false 0x3fdbcb7b1526e50e :=
  log10e.symm

example : Real.e.toNumber = .finite false 0x4005bf0a8b145769 := e_constant.symm

example (x : Real) (p : 0 < x) (h : x.ln p = 1) : x.toNumber = Math.constant .e := by
  rw [Real.e_unique p h,e_constant]

example (x y : Real) : Real.exp (x+y) = x.exp * y.exp := Real.exp_add x y

example (x : Real) : (x.exp).ln (Real.exp_positive x) = x := Real.ln_exp x

example (x : Real) (p : 0 < x) : Real.exp (x.ln p) = x := Real.exp_ln x p

/-- Taking the reciprocal of the already rounded LN10 would give
a different Number. The specification takes the base-10 logarithm
of the mathematical constant e. -/
example : Number.one.divide (Math.constant .ln10) ≠ Math.constant .log10e := by
  decide +kernel

example :
    mathConstants.take 5 =
      [(lit "E",Real.e.toNumber),
       (lit "LN10",(Real.ln (Real.ofInt 10) ten).toNumber),
       (lit "LN2",(Real.ln (Real.ofInt 2) two).toNumber),
       (lit "LOG10E",(Real.log10 Real.e Real.e_positive).toNumber),
       (lit "LOG2E",(Real.log2 Real.e Real.e_positive).toNumber)] := by
  rw [← e_constant,← ln10,← ln2,← log10e,← log2e]
  rfl

example : Math.constantProperty .ln2 =
    ⟨.data (.number (Real.ln (Real.ofInt 2) two).toNumber) false,false,false⟩ := by
  rw [← ln2]
  rfl

end Checks.LogConstants
