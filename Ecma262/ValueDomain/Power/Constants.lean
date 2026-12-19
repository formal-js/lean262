module

public import Ecma262.ValueDomain.LogConstants
public import Ecma262.ValueDomain.Pi
public import Ecma262.ValueDomain.Sqrt.Implementation
public import Ecma262.Runtime.Intrinsics

@[expose] public section

namespace Ecma262.ValueDomain.Constants
open Ecma262.Runtime

/-- Mathematical values of all eight numeric constants of the Math object.
Each denominator and each root carries a proof of its domain. -/
noncomputable def realValue : Math.Constant → Real
  | .e => Real.e
  | .ln10 => Real.ln (.ofInt 10) LogConstants.ten
  | .ln2 => Real.ln (.ofInt 2) LogConstants.two
  | .log10e => Real.log10 Real.e Real.e_positive
  | .log2e => Real.log2 Real.e Real.e_positive
  | .pi => Real.pi
  | .sqrt1_2 =>
    Real.sqrt (Real.divide 1 (.ofInt 2) (Real.ofInt_nonzero (by decide)))
      (.inl (Real.positive_ratio Real.zero_lt_one LogConstants.two))
  | .sqrt2 => Real.sqrt (.ofInt 2) (.inl LogConstants.two)

theorem rounded (c : Math.Constant) : Math.constant c = (realValue c).toNumber := by
  cases c with
  | e => exact LogConstants.e_constant
  | ln10 => exact LogConstants.ln10
  | ln2 => exact LogConstants.ln2
  | log10e => exact LogConstants.log10e
  | log2e => exact LogConstants.log2e
  | pi => exact Real.pi_constant
  | sqrt1_2 => exact SquareRoot.sqrtHalf
  | sqrt2 => exact SquareRoot.sqrt2

theorem property (c : Math.Constant) :
    Math.constantProperty c = ⟨.data (.number (realValue c).toNumber) false,false,false⟩ := by
  rw [Math.constantProperty,rounded]

def names : List (JSString × Math.Constant) :=
  [(lit "E",.e), (lit "LN10",.ln10), (lit "LN2",.ln2), (lit "LOG10E",.log10e),
   (lit "LOG2E",.log2e), (lit "PI",.pi), (lit "SQRT1_2",.sqrt1_2), (lit "SQRT2",.sqrt2)]

noncomputable def bindings :=
  names.map (fun item => (item.1,(realValue item.2).toNumber))

theorem table : mathConstants = bindings := by
  change names.map (fun item => (item.1,Math.constant item.2)) = _
  simp only [bindings,rounded]

/-- The runtime initializer defines the mathematically rounded values as
non-writable, non-enumerable, non-configurable own data properties before
installing the tag and methods. -/
theorem installation (r : Realm) : installMath r = (do
    let m := r.mathObject
    Program.issue (.newIntrinsic m {base := Ordinary.create (some r.objectProto)})
    for (name,n) in bindings do
      definePropertyOrThrow m (.str name) ⟨.data (some (.number n)) (some false),some false,some false⟩
    installTag r m (lit "Math")
    for (name,len,op) in mathMethodsBeforeRandom do installMethods r m [(name,len,.math op)]
    installMethods r m [(lit "random",0,.mathRandom)]
    for (name,len,op) in mathMethodsAfterRandom do installMethods r m [(name,len,.math op)]) := by
  rw [installMath,table]
  rfl

end Ecma262.ValueDomain.Constants
