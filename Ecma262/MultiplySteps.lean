module

public import Ecma262.Number

@[expose] public section

namespace Ecma262.Number

/-- Literal numbered steps of the pinned Number::multiply algorithm.
A zero operand of either sign gives x or y, negated when the other
operand is negative (−0 or below). The final step therefore never sees a
zero operand. ArithmeticProof proves agreement with IEEE multiplication. -/
def multiplySteps : Number → Number → Number
  | .finite a m, .finite b n =>
    if m = 0 then (if b then (Number.finite a m).unaryMinus else .finite a m)
    else if n = 0 then (if a then (Number.finite b n).unaryMinus else .finite b n)
    else multiply (.finite a m) (.finite b n)
  | x, y => multiply x y

end Ecma262.Number
