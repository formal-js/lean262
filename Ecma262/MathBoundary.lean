module

public import Ecma262.Math
public import Ecma262.Properties

@[expose] public section

namespace Ecma262.Math
open Number

/-- Only the branches explicitly delegated by ECMA-262 reach the implementation.
Use exact arguments for the recommended ideal, before any library rounding. -/
inductive Unary where
  | acos | acosh | asin | asinh | atan | atanh | cbrt | cos | cosh | exp
  | expm1 | log | log1p | log2 | log10 | sin | sinh | tan | tanh
  deriving DecidableEq, Repr

inductive Request where
  | function (op : Unary) (argument : Number)
  | multipleOfPi (numerator : Int) (denominator : Nat)
  | atanQuadrant (yNeg xNeg : Bool) (absY absX : Nat)
  | hypot (sumSquaredTicks : Nat)
  | power (base exponent : Number)
  deriving DecidableEq, Repr

inductive Decision where
  | exact (n : Number)
  | external (request : Request)
  deriving DecidableEq, Repr

def Decision.resolve (library : Request → Number) : Decision → Number
  | .exact n => n
  | .external r => library r

def negative : Number → Bool
  | .nan => false
  | .finite s _ | .inf s => s

def decideUnary (op : Unary) (x : Number) : Decision := Id.run do
  if x.isNaN then return .exact .nan
  let negOne := one.unaryMinus
  let outside := one.lessThan (absValue x) == some true
  let ordinary := Decision.external (.function op x)
  match op with
  | .acos =>
    if outside then return .exact .nan
    if x = one then return .exact zero
    return ordinary
  | .acosh =>
    if x = .inf false then return .exact x
    if x = one then return .exact zero
    if x.lessThan one = some true then return .exact .nan
    return ordinary
  | .asin | .atanh =>
    if x.isZero then return .exact x
    if outside then return .exact .nan
    if op = .atanh ∧ absValue x = one then return .exact (.inf (negative x))
    return ordinary
  | .asinh | .cbrt | .sinh =>
    if !x.isFinite || x.isZero then return .exact x
    return ordinary
  | .atan =>
    if x.isZero then return .exact x
    if let .inf s := x then return .external (.multipleOfPi (signed s 1) 2)
    return ordinary
  | .cos | .sin | .tan =>
    if !x.isFinite then return .exact .nan
    if x.isZero then return .exact (if op = .cos then one else x)
    return ordinary
  | .cosh =>
    if !x.isFinite then return .exact (.inf false)
    if x.isZero then return .exact one
    return ordinary
  | .tanh =>
    if x.isZero then return .exact x
    if let .inf s := x then return .exact (if s then negOne else one)
    return ordinary
  | .exp | .expm1 =>
    if x = .inf false then return .exact x
    if x.isZero then return .exact (if op = .exp then one else x)
    if x = .inf true then return .exact (if op = .exp then zero else negOne)
    return ordinary
  | .log | .log2 | .log10 =>
    if x = .inf false then return .exact x
    if x = one then return .exact zero
    if x.isZero then return .exact (.inf true)
    if negative x then return .exact .nan
    return ordinary
  | .log1p =>
    if x.isZero || x == .inf false then return .exact x
    if x = negOne then return .exact (.inf true)
    if x.lessThan negOne = some true then return .exact .nan
    return ordinary

def unary (op : Unary) (cfg : RealmOptions) (x : Value) : Eval Decision := do
  return decideUnary op (← toNumber cfg x)

def decideAtan2 (y x : Number) : Decision :=
  let pi := fun n d => Decision.external (.multipleOfPi (signed (negative y) n) d)
  let axis := if negative x then pi 1 1 else .exact (.finite (negative y) 0)
  match y,x with
  | .nan, _ | _, .nan => .exact .nan
  | .inf _, .inf s => pi (if s then 3 else 1) 4
  | .inf _, _ => pi 1 2
  | _, .inf _ => axis
  | .finite a m, .finite b n =>
    if m = 0 then axis else if n = 0 then pi 1 2
    else .external (.atanQuadrant a b (ticks m) (ticks n))

def atan2 (cfg : RealmOptions) (y x : Value) : Eval Decision := do
  let a ← toNumber cfg y
  let b ← toNumber cfg x
  return decideAtan2 a b

def decideHypot (xs : List Number) : Decision :=
  if xs.any (fun n => !n.isFinite && !n.isNaN) then .exact (.inf false)
  else if xs.any Number.isNaN then .exact .nan
  else if xs.all Number.isZero then .exact zero
  else .external (.hypot (xs.foldl (fun total n => match n with
    | .finite _ m => total + ticks m ^ 2
    | _ => total) 0))

def hypot (cfg : RealmOptions) (xs : List Value) : Eval Decision := do
  return decideHypot (← xs.mapM (toNumber cfg))

def resolvePower (library : Request → Number) : Power → Number
  | .exact x => x
  | .approximate b e => library (.power b e)

/-- The exact range and cross-realm sequence constraints. The draft gives
no quantitative tolerance for "approximately uniform". -/
structure RandomStreams (Realm : Type) where
  stream : Realm → Nat → Number
  range : ∀ r i, negative (stream r i) = false ∧ (stream r i).lessThan one = some true
  distinct : ∀ r s, r ≠ s → ∃ i, stream r i ≠ stream s i

inductive Constant where | e | ln10 | ln2 | log10e | log2e | pi | sqrt1_2 | sqrt2
def constant : Constant → Number
  | .e => .finite false 0x4005bf0a8b145769
  | .ln10 => .finite false 0x40026bb1bbb55516
  | .ln2 => .finite false 0x3fe62e42fefa39ef
  | .log10e => .finite false 0x3fdbcb7b1526e50e
  | .log2e => .finite false 0x3ff71547652b82fe
  | .pi => .finite false 0x400921fb54442d18
  | .sqrt1_2 => sqrtValue (.finite false 0x3fe0000000000000)
  | .sqrt2 => sqrtValue (ofInt 2)

def constantProperty (k : Constant) : Property :=
  ⟨.data (.number (constant k)) false, false, false⟩

theorem nan_propagates (op : Unary) : decideUnary op .nan = .exact .nan := by
  cases op <;> rfl

theorem exact_independent (a b : Request → Number) (d : Decision) (x : Number)
    (h : d = .exact x) : d.resolve a = d.resolve b := by subst d; rfl

theorem infinite_hypot (xs : List Number) (s : Bool) :
    decideHypot (.inf s :: xs) = .exact (.inf false) := by
  simp [decideHypot,isFinite,isNaN]
end Ecma262.Math
