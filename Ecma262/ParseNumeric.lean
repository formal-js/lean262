module

public import Ecma262.Number

@[expose] public section

namespace Ecma262.NumericText

def white (n : Nat) : Bool :=
  [9,10,11,12,13,32,160,5760,8232,8233,8239,8287,12288,65279].contains n ||
    decide (8192 ≤ n ∧ n ≤ 8202)

def trim (s : JSString) : List Nat :=
  (((s.val.map Fin.val).dropWhile white).reverse.dropWhile white).reverse

def sign : List Nat → Bool × List Nat
  | 43 :: xs => (false, xs)
  | 45 :: xs => (true, xs)
  | xs => (false, xs)

def digitValue (c : Nat) : Nat :=
  if 48 ≤ c ∧ c ≤ 57 then c-48
  else if 65 ≤ c ∧ c ≤ 90 then c-55
  else if 97 ≤ c ∧ c ≤ 122 then c-87
  else 36

def readDigits (base : Radix) (xs : List Nat) : Option Nat := do
  guard (!xs.isEmpty)
  xs.foldlM (fun acc c => do
    let d := digitValue c
    guard (d < base.val)
    return acc * base.val + d) 0

def nonDecimal : List Nat → Option Nat
  | 48 :: c :: xs =>
    if c = 88 ∨ c = 120 then readDigits ⟨16, by decide⟩ xs
    else if c = 66 ∨ c = 98 then readDigits ⟨2, by decide⟩ xs
    else if c = 79 ∨ c = 111 then readDigits ⟨8, by decide⟩ xs
    else none
  | _ => none

def signedInteger (xs : List Nat) : Option Int := do
  let (neg, body) := sign xs
  return Number.signed neg (← readDigits decimal body)

def stringToBigInt (s : JSString) : Option Int :=
  match trim s with
  | [] => some 0
  | xs => (nonDecimal xs).map Int.ofNat <|> signedInteger xs

/-- An implementation chooses between truncation and increment at the
20th significant digit. The arguments describe the normalized mathematical
value so equivalent decimal spellings share the same choice. -/
abbrev Choice := Nat → Int → Bool

def roundMVResult (up : Choice) (ds : List Nat) (exponent : Int) : Number := Id.run do
  let significant := ds.dropWhile (· == 48)
  if significant.isEmpty then return .zero
  let trimmed := (significant.reverse.dropWhile (· == 48)).reverse
  let e := exponent + (Int.ofNat significant.length - Int.ofNat trimmed.length)
  let shift := trimmed.length - 20
  let m := (trimmed.take 20).foldl (fun a d => 10*a + (d-48)) 0
  let actual := trimmed.foldl (fun a d => 10*a + (d-48)) 0
  let coeff := if shift > 0 && up actual e then m+1 else m
  let power := e + shift
  -- For nonzero coefficients up to 10^20 these lie past the rounding boundaries.
  if power > 308 then return .inf false
  if power < -344 then return .zero
  return Number.roundTicks false (coeff * 10^power.toNat * Number.scale) (10^(-power).toNat)
    (Nat.pow_pos (by decide))

def decimalNumber (up : Choice) (xs : List Nat) : Option Number := do
  let (neg, rest) := sign xs
  if rest = [73,110,102,105,110,105,116,121] then return .inf neg
  let beforeExp := fun d => d != 69 && d != 101
  let exponent ← match rest.dropWhile beforeExp with
    | [] => some 0
    | _ :: es => signedInteger es
  let mantissa := rest.takeWhile beforeExp
  let whole := mantissa.takeWhile (· != 46)
  let frac := (mantissa.dropWhile (· != 46)).drop 1
  let ds := whole ++ frac
  guard (!ds.isEmpty && ds.all (fun c => digitValue c < 10))
  let n := roundMVResult up ds (exponent - frac.length)
  return if neg then n.unaryMinus else n

def stringToNumber (up : Choice) (s : JSString) : Number :=
  match trim s with
  | [] => .zero
  | xs => match nonDecimal xs with
    | some n => Number.ofInt n
    | none => (decimalNumber up xs).getD .nan
end Ecma262.NumericText
