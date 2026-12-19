module

public import Ecma262.Conversion

@[expose] public section

namespace Ecma262

def stringOf (p : Primitive) : Eval JSString :=
  match p with
  | ⟨.string s, _⟩ => .done s
  | ⟨.undefined, _⟩ => .done ⟨[117,110,100,101,102,105,110,101,100], by decide⟩
  | ⟨.null, _⟩ => .done ⟨[110,117,108,108], by decide⟩
  | ⟨.boolean true, _⟩ => .done ⟨[116,114,117,101], by decide⟩
  | ⟨.boolean false, _⟩ => .done ⟨[102,97,108,115,101], by decide⟩
  | ⟨.number n, _⟩ => .format n (fun s => .done s.val)
  | ⟨.bigint n, _⟩ => .bigText n (fun s => .done s.val)
  | ⟨.symbol _, _⟩ => .raise .typeError
  | ⟨.object _, h⟩ => False.elim (h rfl)

def toJSString (cfg : RealmOptions) (v : Value) : Eval JSString := do
  stringOf (← toPrimitive cfg v .string)

def toPropertyKey (cfg : RealmOptions) (v : Value) : Eval Key := do
  let p ← toPrimitive cfg v .string
  if let .symbol s := p.val then return .sym s
  return .str (← stringOf p)

def canonicalNumericIndexString (cfg : RealmOptions) (s : JSString) : Eval (Option Number) := do
  if s.val = [45,48] then return some .negZero
  let n := NumericText.stringToNumber cfg.roundUp s
  let repr ← Eval.format n .done
  return if repr.val = s then some n else none

def numericLess : Numeric → Numeric → Option Bool
  | .number x, .number y => x.lessThan y
  | .bigint x, .bigint y => some (BigInt.lessThan x y)
  | .number .nan, _ | _, .number .nan => none
  | .number (.inf s), _ => some s
  | _, .number (.inf s) => some (!s)
  | .number (.finite s m), .bigint z =>
    some (decide (Number.signed s (Number.ticks m) < z * Number.scale))
  | .bigint z, .number (.finite s m) =>
    some (decide (z * Number.scale < Number.signed s (Number.ticks m)))

def primitiveLess (cfg : RealmOptions) (x y : Primitive) : Eval (Option Bool) := do
  match x.val, y.val with
  | .string s, .string t => return some (decide (s.val < t.val))
  | .string s, .bigint z => return (NumericText.stringToBigInt s).map (BigInt.lessThan · z)
  | .bigint z, .string s => return (NumericText.stringToBigInt s).map (BigInt.lessThan z)
  | _, _ => return numericLess (← numericOf cfg x) (← numericOf cfg y)

def isLessThan (cfg : RealmOptions) (x y : Value) (leftFirst : Bool) : Eval (Option Bool) := do
  if leftFirst then
    let a ← toPrimitive cfg x .number
    let b ← toPrimitive cfg y .number
    primitiveLess cfg a b
  else
    let b ← toPrimitive cfg y .number
    let a ← toPrimitive cfg x .number
    primitiveLess cfg a b

def booleanToNumber : Value → Value
  | .boolean b => .number (boolNumber b)
  | v => v

def loosePrimitives (cfg : RealmOptions) (x y : Value) : Bool :=
  match booleanToNumber x, booleanToNumber y with
  | .null, .undefined | .undefined, .null => true
  | .number n, .string s | .string s, .number n =>
    n.equal (NumericText.stringToNumber cfg.roundUp s)
  | .bigint n, .string s | .string s, .bigint n => NumericText.stringToBigInt s == some n
  | .bigint z, .number (.finite s m) | .number (.finite s m), .bigint z =>
    decide (z * Number.scale = Number.signed s (Number.ticks m))
  | a, b => Value.isStrictlyEqual a b

def isLooselyEqual (cfg : RealmOptions) (x y : Value) : Eval Bool := do
  match x, y with
  | .object a, .object b => return decide (a = b)
  | .object o, .null | .object o, .undefined | .null, .object o | .undefined, .object o =>
    return cfg.web.enabled && cfg.web.hasIsHTMLDDA o
  | .object _, _ => return loosePrimitives cfg (← toPrimitive cfg x).val y
  | _, .object _ => return loosePrimitives cfg x (← toPrimitive cfg y).val
  | _, _ => return loosePrimitives cfg x y

def numberIsNaN : Value → Bool | .number n => n.isNaN | _ => false
def numberIsFinite : Value → Bool | .number n => n.isFinite | _ => false
def numberIsInteger : Value → Bool | .number n => n.isIntegral | _ => false
def numberIsSafeInteger : Value → Bool
  | .number n => n.isIntegral && decide (n.intForBits.natAbs < 2^53)
  | _ => false

def globalIsNaN (cfg : RealmOptions) (v : Value) : Eval Bool := do
  return (← toNumber cfg v).isNaN
def globalIsFinite (cfg : RealmOptions) (v : Value) : Eval Bool := do
  return (← toNumber cfg v).isFinite

def asIntN (cfg : RealmOptions) (bits v : Value) : Eval Int := do
  let w ← toIndex cfg bits
  let n ← toBigInt cfg v
  if h : 0 < w then return toFixedSizeInteger (.finite n) true w h
  return 0

def asUintN (cfg : RealmOptions) (bits v : Value) : Eval Int := do
  let w ← toIndex cfg bits
  let n ← toBigInt cfg v
  return n % 2^w
end Ecma262
