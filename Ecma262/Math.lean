module

public import Ecma262.Comparison
public import Ecma262.Rounding

@[expose] public section

namespace Ecma262.Math
open Number

def absValue : Number → Number
  | .nan => .nan
  | .inf _ => .inf false
  | .finite _ m => .finite false m

def signValue (n : Number) : Number :=
  if n.isNaN || n.isZero then n
  else if n.lessThan zero = some true then one.unaryMinus else one

inductive Mode where | floor | ceil | trunc | round

def integerValue (mode : Mode) : Number → Number
  | .finite s m =>
    let t := ticks m
    let q := t / scale
    let r := t % scale
    let increment := match mode with
      | .floor => s && r != 0
      | .ceil => !s && r != 0
      | .trunc => false
      | .round => decide (2*r > scale) || (!s && 2*r == scale)
    let n := if increment then q+1 else q
    roundTicks s (n * scale) 1 (by decide)
  | n => n

/-- The root in ticks is sqrt(ticks m * 2^1074). Locate its binade by
integer square root. Compare against the exact square of the midpoint
between consecutive representable values, without first rounding the root. -/
def sqrtValue : Number → Number
  | .nan | .inf true => .nan
  | .inf false => .inf false
  | .finite s m =>
    if m = 0 then .finite s m else if s then .nan else
    let r := ticks m * scale
    let step := 2^(r.sqrt.log2 - 52)
    let q := r.sqrt / step
    let midpointSquaredTimesFour := ((2*q+1)*step)^2
    let up := 4*r > midpointSquaredTimesFour ∨
              (4*r = midpointSquaredTimesFour ∧ q%2 = 1)
    let chosen := if up then q+1 else q
    roundTicks false (chosen * step) 1 (by decide)

def clz32Value (n : Number) : Number :=
  if n.toUint32 = 0 then ofInt 32 else ofInt (31 - n.toUint32.log2 : Nat)

def lift1 (f : Number → Number) (cfg : RealmOptions) (v : Value) : Eval Number := do
  return f (← toNumber cfg v)

def abs := lift1 absValue
def ceil := lift1 (integerValue .ceil)
def floor := lift1 (integerValue .floor)
def trunc := lift1 (integerValue .trunc)
def round := lift1 (integerValue .round)
def clz32 := lift1 clz32Value
def sign := lift1 signValue
def sqrt := lift1 sqrtValue

def imul (cfg : RealmOptions) (x y : Value) : Eval Number := do
  let a ← toNumber cfg x
  let b ← toNumber cfg y
  return ofInt (a.bits * b.bits).toInt

def pow (cfg : RealmOptions) (x y : Value) : Eval Power := do
  let base ← toNumber cfg x
  let exponent ← toNumber cfg y
  return base.exponentiate exponent

def greater (a b : Number) : Number :=
  if a.isNaN || b.isNaN then .nan
  else if a.isZero && b.isZero then (if b = zero then b else a)
  else if a.lessThan b = some true then b else a

def lesser (a b : Number) : Number :=
  if a.isNaN || b.isNaN then .nan
  else if a.isZero && b.isZero then (if b = negZero then b else a)
  else if b.lessThan a = some true then b else a

def max (cfg : RealmOptions) (args : List Value) : Eval Number := do
  let ns ← args.mapM (toNumber cfg)
  return ns.foldl greater (.inf true)
def min (cfg : RealmOptions) (args : List Value) : Eval Number := do
  let ns ← args.mapM (toNumber cfg)
  return ns.foldl lesser (.inf false)

inductive Sum where
  | minusZero
  | finite (totalTicks : Int)
  | inf (negative : Bool)
  | nan
  deriving DecidableEq

def Sum.accumulate : Sum → Number → Sum
  | .nan, _ | _, .nan => .nan
  | .inf s, .inf t => if s = t then .inf s else .nan
  | _, .inf s | .inf s, _ => .inf s
  | .minusZero, .finite s m =>
    if s && m == 0 then .minusZero else .finite (signed s (ticks m))
  | .finite z, .finite s m => .finite (z + signed s (ticks m))

def Sum.finish : Sum → Number
  | .minusZero => .negZero
  | .nan => .nan
  | .inf s => .inf s
  | .finite z => roundTicks (z < 0) z.natAbs 1 (by decide)

inductive SumStep where
  | requestNext (state : Sum) (count : Nat)
  | closeWith (err : Fault)
  | done (n : Number)

/-- IteratorStepValue has returned the supplied value, or none for done.
The close request carries the pending abrupt completion into IteratorClose. -/
def sumPreciseStep (s : Sum) (count : Nat) (next : Option Value) : SumStep :=
  match next with
  | none => .done s.finish
  | some v =>
    if count ≥ 2^53-1 then .closeWith .rangeError
    else match v with
      | .number n => .requestNext (s.accumulate n) (count+1)
      | _ => .closeWith .typeError

theorem sum_finite_exact (z : Int) (xs : List (Bool × Magnitude)) :
    xs.foldl (fun a p => a.accumulate (.finite p.1 p.2)) (Sum.finite z) =
      Sum.finite (z + (xs.map (fun p => signed p.1 (ticks p.2))).sum) := by
  induction xs generalizing z with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ← Int.add_assoc]
    exact ih (z + signed p.1 (ticks p.2))

theorem max_negative_zero (x : Number) (h : x.isZero) : greater x zero = zero := by
  cases x <;> simp_all [isZero, greater, isNaN, zero]

theorem min_positive_zero (x : Number) (h : x.isZero) : lesser x negZero = negZero := by
  cases x <;> simp_all [isZero, lesser, isNaN, negZero]
end Ecma262.Math
