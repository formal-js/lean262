module

public import Ecma262.Text

@[expose] public section

namespace Ecma262
inductive Fault where
  | rangeError | typeError | syntaxError | referenceError | uriError
  deriving DecidableEq, Repr
abbrev Result := Except Fault
inductive BitOp where | and | xor | or
  deriving DecidableEq, Repr

abbrev Radix := { n : Nat // 2 ≤ n ∧ n ≤ 36 }
def decimal : Radix := ⟨10, by decide⟩

def digit (n : Fin 36) : Unit16 :=
  ⟨if n.val < 10 then 48 + n.val else 87 + n.val, by split <;> omega⟩

def digits (b : Radix) (n : Nat) : Units :=
  let d := digit ⟨n % b.val, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by have := b.property; omega)) b.property.2⟩
  if h : n < b.val then [d] else digits b (n / b.val) ++ [d]
termination_by n
decreasing_by have := b.property; exact Nat.div_lt_self (by omega) (by omega)

namespace BigInt
def unaryMinus (x : Int) := -x
def bitwiseNOT (x : Int) := -x - 1
def exponentiate (x y : Int) : Result Int :=
  if y < 0 then .error .rangeError else .ok (x ^ y.toNat)
def multiply (x y : Int) := x * y
def divide (x y : Int) : Result Int :=
  if y = 0 then .error .rangeError else .ok (x.tdiv y)
def remainder (x y : Int) : Result Int :=
  if y = 0 then .error .rangeError else .ok (x - y * x.tdiv y)
def add (x y : Int) := x + y
def subtract (x y : Int) := x - y
def leftShift (x y : Int) : Int :=
  if y < 0 then x / 2^y.natAbs else x * 2^y.toNat
def signedRightShift (x y : Int) := leftShift x (-y)
def unsignedRightShift (_ _ : Int) : Result Int := .error .typeError
def lessThan (x y : Int) := decide (x < y)
def equal (x y : Int) := x == y

def combine (op : BitOp) (x y : Int) : Int :=
  let a := x % 2 == 1
  let b := y % 2 == 1
  if (match op with | .and => a && b | .xor => a ^^ b | .or => a || b) then 1 else 0

/-- Removing the low bits leaves an infinite constant sign extension at 0 and -1. -/
def bitwiseOp (op : BitOp) (x y : Int) : Int :=
  let bit := combine op x y
  if (x = 0 ∨ x = -1) ∧ (y = 0 ∨ y = -1) then -bit
  else bit + 2 * bitwiseOp op (x / 2) (y / 2)
termination_by x.natAbs + y.natAbs
decreasing_by omega

def bitwiseAND := bitwiseOp .and
def bitwiseXOR := bitwiseOp .xor
def bitwiseOR := bitwiseOp .or

def render (x : Int) (b : Radix) : Units :=
  (if x < 0 then [45] else []) ++ digits b x.natAbs

/-- String values have a length bound, mathematical integers do not. -/
def ToString (x : Int) (b : Radix) (s : JSString) : Prop := s.val = render x b

theorem div_rem (x y q r : Int) (hq : divide x y = .ok q) (hr : remainder x y = .ok r) :
    y ≠ 0 ∧ x = y * q + r := by
  by_cases h : y = 0
  · simp [divide, h] at hq
  · simp [divide, remainder, h] at hq hr
    subst q r; exact ⟨h, by omega⟩

theorem xor_self (x : Int) : bitwiseXOR x x = 0 := by
  unfold bitwiseXOR
  rw [bitwiseOp]
  have h : combine .xor x x = 0 := by simp [combine]
  split
  · simp [h]
  · have ih := xor_self (x / 2)
    unfold bitwiseXOR at ih
    simp [h, ih]
termination_by x.natAbs
decreasing_by omega
end BigInt
end Ecma262
