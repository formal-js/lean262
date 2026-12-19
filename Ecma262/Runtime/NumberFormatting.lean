module

public import Ecma262.Runtime.Keyed

@[expose] public section

namespace Ecma262.Runtime

def thisNumberValue (recv : Value) : Program Number := do
  match recv with
  | .number n => return n
  | .object obj =>
    let some (.number n) := (← read obj).primitive | .raise .typeError
    return n
  | _ => .raise .typeError

namespace NumberFormat
set_option exponentiation.threshold 4096

/-- Each tick is 2^(-1074). Multiplying the tick count by 5^1074 gives
the exact integer coefficient at decimal scale 10^(-1074). -/
def scaled (m : Magnitude) := Number.ticks m * 5^1074

theorem scaled_exact (m : Magnitude) :
    scaled m * Number.scale = Number.ticks m * 10^1074 := by
  unfold scaled Number.scale
  rw [Nat.mul_assoc, ← Nat.mul_pow]

/-- Binary search in an interval of 2^bits consecutive powers of ten. -/
def decade (n lo : Nat) : Nat → Nat
  | 0 => lo
  | k + 1 =>
    let mid := lo + 2^k
    if n < 10^mid then decade n lo k else decade n mid k

theorem decade_bounds (n lo bits : Nat) (lower : 10^lo ≤ n) (upper : n < 10^(lo + 2^bits)) :
    10^(decade n lo bits) ≤ n ∧ n < 10^(decade n lo bits + 1) := by
  induction bits generalizing lo with
  | zero => exact ⟨lower,upper⟩
  | succ k ih =>
    rw [decade]
    simp only
    split
    next h => exact ih lo lower h
    next h =>
      apply ih _ (Nat.le_of_not_gt h)
      rw [show lo + 2^k + 2^k = lo + 2^(k+1) by rw [Nat.pow_succ]; omega]
      exact upper

theorem scaled_bounds (m : Magnitude) (positive : m ≠ 0) :
    1 ≤ scaled m ∧ scaled m < 10^(2^11) := by
  have limit := m.isLt
  have ticks : Number.ticks m < 2^2098 := by
    simp only [Number.ticks]
    split
    · omega
    · have left : 2^52 + m.val % 2^52 < 2^53 := by omega
      have right : m.val / 2^52 - 1 ≤ 2045 := by omega
      calc
        _ ≤ (2^52 + m.val % 2^52) * 2^2045 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) right)
        _ < 2^53 * 2^2045 := Nat.mul_lt_mul_of_pos_right left (by decide)
        _ = 2^2098 := by decide
  constructor
  · exact Nat.mul_pos (Number.ticks_positive m positive) (Nat.pow_pos (by decide))
  · exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right ticks
      (Nat.pow_pos (show 0 < 5 by decide) (n := 1074))) (by decide)

/-- Closest integer to n/d, taking the larger integer at a midpoint. -/
def nearest (n d : Nat) : Nat :=
  n / d + if 2 * (n % d) ≥ d then 1 else 0

def fixedInteger (m : Magnitude) (count : Nat) : Nat :=
  nearest (Number.ticks m * 10^count) Number.scale

structure Decimal where
  coefficient : Nat
  exponent : Int
  deriving DecidableEq, Repr

/-- Exponent and coefficient for one leading digit and f digits after the
decimal point. If rounding carries beyond the last digit, renormalize once. -/
def significant (m : Magnitude) (f : Nat) : Decimal :=
  let n := scaled m
  let d := decade n 0 11
  let q := nearest (n * 10^f) (10^d)
  if q = 10^(f+1) then ⟨10^f, (d : Int) + 1 - 1074⟩
  else ⟨q, (d : Int) - 1074⟩

def sign (negative : Bool) (m : Magnitude) : Units :=
  if negative && m != 0 then [45] else []

def point (ds : Units) (before : Nat) : Units := ds.take before ++ [46] ++ ds.drop before

def scientific (ds : Units) (f : Nat) (e : Int) : Units :=
  (if f = 0 then ds else point ds 1) ++ [101, if e < 0 then 45 else 43] ++ digits decimal e.natAbs

def fixedUnits (m : Magnitude) (f : Nat) : Units :=
  let ds := digits decimal (fixedInteger m f)
  if f = 0 then ds else
    let padded := List.replicate (f + 1 - ds.length) 48 ++ ds
    point padded (padded.length - f)

def parts (m : Magnitude) (f : Nat) : Units × Int :=
  if m = 0 then (List.replicate (f+1) 48,0)
  else
    let n := significant m f
    (digits decimal n.coefficient,n.exponent)

def exponentialUnits (m : Magnitude) (f : Nat) : Units :=
  let (ds,e) := parts m f
  scientific ds f e

def precisionUnits (m : Magnitude) (p : Nat) : Units :=
  let (ds,e) := parts m (p-1)
  if e < -6 ∨ e ≥ p then scientific ds (p-1) e
  else if e = (p : Int) - 1 then ds
  else if e ≥ 0 then point ds (e.toNat + 1)
  else [48,46] ++ List.replicate (e + 1).natAbs 48 ++ ds

def formatDecimal (n : Number) : Program JSString := do
  return (← Program.issue (.format n decimal)).val

def checkCount (lo : Nat) (n : Extended) : Program Nat := do
  let .finite z := n | .raise .rangeError
  if z < lo ∨ z > 100 then return ← .raise .rangeError
  return z.toNat

/-- The shortest-roundtrip case admits every minimal decimal numeral.
The decimal point is moved to follow the leading digit. -/
def shortestExponential (m : Magnitude) : Program Units := do
  let w := (← Program.issue (.shortestDecimal m)).val
  return scientific (digits decimal w.s) (w.k - 1) (w.n - 1)

def toExponential (r : Realm) (recv digits : Value) : Program Value := do
  let x ← thisNumberValue recv
  let count ← interpret (toIntegerOrInfinity r.options digits)
  let .finite negative m := x | return .string (← formatDecimal x)
  let f ← checkCount 0 count
  let body ← if digits = .undefined ∧ m ≠ 0 then shortestExponential m
             else pure (exponentialUnits m f)
  return .string (← buildString (sign negative m ++ body))

def toFixed (r : Realm) (recv digits : Value) : Program Value := do
  let x ← thisNumberValue recv
  let count ← interpret (toIntegerOrInfinity r.options digits)
  let f ← checkCount 0 count
  let .finite negative m := x | return .string (← formatDecimal x)
  let body ← if Number.ticks m ≥ 10^21 * Number.scale then do
    pure (← formatDecimal (.finite false m)).val
    else pure (fixedUnits m f)
  return .string (← buildString (sign negative m ++ body))

def toPrecision (r : Realm) (recv digits : Value) : Program Value := do
  let x ← thisNumberValue recv
  if digits = .undefined then return .string (← formatDecimal x)
  let count ← interpret (toIntegerOrInfinity r.options digits)
  let .finite negative m := x | return .string (← formatDecimal x)
  let p ← checkCount 1 count
  return .string (← buildString (sign negative m ++ precisionUnits m p))

end NumberFormat
end Ecma262.Runtime
