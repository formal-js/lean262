module

public import Ecma262.MultiplySteps
public import Ecma262.Comparison

@[expose] public section

namespace Ecma262
inductive BinaryOp where
  | pow | mul | div | rem | add | sub | shl | shr | ushr | band | bxor | bor
  deriving DecidableEq

def bigintOp (op : BinaryOp) (x y : Int) : Result Int :=
  match op with
  | .pow => BigInt.exponentiate x y
  | .mul => .ok (BigInt.multiply x y)
  | .div => BigInt.divide x y
  | .rem => BigInt.remainder x y
  | .add => .ok (BigInt.add x y)
  | .sub => .ok (BigInt.subtract x y)
  | .shl => .ok (BigInt.leftShift x y)
  | .shr => .ok (BigInt.signedRightShift x y)
  | .ushr => BigInt.unsignedRightShift x y
  | .band => .ok (BigInt.bitwiseAND x y)
  | .bxor => .ok (BigInt.bitwiseXOR x y)
  | .bor => .ok (BigInt.bitwiseOR x y)

def numberOp (op : BinaryOp) (x y : Number) : Number.Power :=
  match op with
  | .pow => x.exponentiate y
  | .mul => .exact (x.multiplySteps y)
  | .div => .exact (x.divide y)
  | .rem => .exact (x.remainder y)
  | .add => .exact (x.add y)
  | .sub => .exact (x.subtract y)
  | .shl => .exact (x.leftShift y)
  | .shr => .exact (x.signedRightShift y)
  | .ushr => .exact (x.unsignedRightShift y)
  | .band => .exact (x.bitwiseAND y)
  | .bxor => .exact (x.bitwiseXOR y)
  | .bor => .exact (x.bitwiseOR y)

/-- An implementation-approximated power remains an explicit obligation.
Concatenation requires that a String with the indicated units exists. -/
inductive BinaryResult where
  | value (v : Value)
  | power (base exponent : Number)
  | concat (x y : JSString)

def numericOp (x : Numeric) (op : BinaryOp) (y : Numeric) : Eval BinaryResult :=
  match x,y with
  | .bigint a,.bigint b =>
    match bigintOp op a b with
    | .ok z => .done (.value (.bigint z))
    | .error e => .raise e
  | .number a,.number b =>
    match numberOp op a b with
    | .exact n => .done (.value (.number n))
    | .approximate base power => .done (.power base power)
  | _,_ => .raise .typeError

def applyStringOrNumericBinaryOperator (cfg : RealmOptions) (x : Value) (op : BinaryOp)
    (y : Value) : Eval BinaryResult := do
  if op = .add then
    let a ← toPrimitive cfg x
    let b ← toPrimitive cfg y
    if a.val.kind = .string ∨ b.val.kind = .string then
      let s ← stringOf a
      let t ← stringOf b
      if h : (s.val ++ t.val).length < 2^53 then
        return .value (.string ⟨s.val ++ t.val,h⟩)
      return .concat s t
    numericOp (← numericOf cfg a) op (← numericOf cfg b)
  else
    numericOp (← toNumeric cfg x) op (← toNumeric cfg y)

theorem mixed_types (z : Int) (n : Number) (op : BinaryOp) :
    numericOp (.number n) op (.bigint z) = .raise .typeError ∧
    numericOp (.bigint z) op (.number n) = .raise .typeError := ⟨rfl,rfl⟩
end Ecma262
