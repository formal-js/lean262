module

public import Ecma262.Values
public import Ecma262.ParseNumeric

@[expose] public section

namespace Ecma262
/-- The continuations describe normal returns. A throwing Get or Call
ends the computation at that request without invoking its continuation. -/
inductive Eval (α : Type) where
  | done (x : α)
  | raise (err : Fault)
  | get (obj : ObjectId) (key : Key) (next : Value → Eval α)
  | callable (obj : ObjectId) (next : Bool → Eval α)
  | call (fn : ObjectId) (receiver : Value) (args : List Value) (next : Value → Eval α)
  | bigText (n : Int) (next : { s : JSString // BigInt.ToString n decimal s } → Eval α)
  | format (n : Number) (next : { s : JSString // n.ToString decimal s } → Eval α)

namespace Eval
def bind (x : Eval α) (f : α → Eval β) : Eval β :=
  match x with
  | .done a => f a
  | .raise e => .raise e
  | .get o k next => .get o k (fun v => bind (next v) f)
  | .callable o next => .callable o (fun b => bind (next b) f)
  | .call fn o args next => .call fn o args (fun v => bind (next v) f)
  | .bigText n next => .bigText n (fun s => bind (next s) f)
  | .format n next => .format n (fun s => bind (next s) f)

instance : Monad Eval where
  pure := done
  bind := bind

theorem bind_done (x : Eval α) : bind x done = x := by
  induction x <;> simp_all [bind, funext_iff]
end Eval

structure RealmOptions where
  toPrimitiveSymbol : SymbolId
  web : Value.WebCompat
  roundUp : NumericText.Choice

abbrev Primitive := { v : Value // v.kind ≠ .object }
inductive Hint where | number | string | default

def Hint.text : Hint → JSString
  | .number => ⟨[110,117,109,98,101,114], by decide⟩
  | .string => ⟨[115,116,114,105,110,103], by decide⟩
  | .default => ⟨[100,101,102,97,117,108,116], by decide⟩

def valueOfKey : Key := .str ⟨[118,97,108,117,101,79,102], by decide⟩
def toStringKey : Key := .str ⟨[116,111,83,116,114,105,110,103], by decide⟩

def tryMethods (o : ObjectId) : List Key → Eval Primitive
  | [] => .raise .typeError
  | key :: rest => do
    let method ← Eval.get o key .done
    if let .object fn := method then
      if ← Eval.callable fn .done then
        let result ← Eval.call fn (.object o) [] .done
        if h : result.kind ≠ .object then return ⟨result,h⟩
    tryMethods o rest

def ordinaryToPrimitive (o : ObjectId) (hint : Hint) : Eval Primitive :=
  tryMethods o (match hint with
    | .string => [toStringKey, valueOfKey]
    | _ => [valueOfKey, toStringKey])

def toPrimitive (cfg : RealmOptions) (v : Value) (hint : Hint := .default) : Eval Primitive := do
  match v with
  | .object o =>
    let method ← Eval.get o (.sym cfg.toPrimitiveSymbol) .done
    match method with
    | .undefined | .null => ordinaryToPrimitive o hint
    | .object fn =>
      if !(← Eval.callable fn .done) then return ← .raise .typeError
      let result ← Eval.call fn v [.string hint.text] .done
      if h : result.kind ≠ .object then return ⟨result,h⟩
      .raise .typeError
    | _ => .raise .typeError
  | .undefined => return ⟨.undefined, by simp [Value.kind]⟩
  | .null => return ⟨.null, by simp [Value.kind]⟩
  | .boolean b => return ⟨.boolean b, by simp [Value.kind]⟩
  | .number n => return ⟨.number n, by simp [Value.kind]⟩
  | .bigint z => return ⟨.bigint z, by simp [Value.kind]⟩
  | .symbol s => return ⟨.symbol s, by simp [Value.kind]⟩
  | .string s => return ⟨.string s, by simp [Value.kind]⟩

def boolNumber (b : Bool) := if b then Number.one else Number.zero

def numberOf (cfg : RealmOptions) (p : Primitive) : Eval Number :=
  match p with
  | ⟨.number n, _⟩ => .done n
  | ⟨.symbol _, _⟩ | ⟨.bigint _, _⟩ => .raise .typeError
  | ⟨.undefined, _⟩ => .done .nan
  | ⟨.null, _⟩ => .done .zero
  | ⟨.boolean b, _⟩ => .done (boolNumber b)
  | ⟨.string s, _⟩ => .done (NumericText.stringToNumber cfg.roundUp s)
  | ⟨.object _, h⟩ => False.elim (h rfl)

def toNumber (cfg : RealmOptions) (x : Value) : Eval Number := do
  numberOf cfg (← toPrimitive cfg x .number)

inductive Numeric where | number (n : Number) | bigint (i : Int)
def numericOf (cfg : RealmOptions) (p : Primitive) : Eval Numeric := do
  if let .bigint z := p.val then return .bigint z
  return .number (← numberOf cfg p)

def toNumeric (cfg : RealmOptions) (v : Value) : Eval Numeric := do
  numericOf cfg (← toPrimitive cfg v .number)

def toBigInt (cfg : RealmOptions) (x : Value) : Eval Int := do
  let p ← toPrimitive cfg x .number
  match p.val with
  | .boolean b => return if b then 1 else 0
  | .bigint z => return z
  | .string s =>
    match NumericText.stringToBigInt s with
    | none => .raise .syntaxError
    | some z => return z
  | _ => .raise .typeError

def numberToBigInt (n : Number) : Eval Int :=
  if n.isIntegral then .done n.intForBits else .raise .rangeError

inductive Extended where
  | inf (negative : Bool)
  | finite (value : Int)
  deriving DecidableEq

def toIntegerOrInfinity (cfg : RealmOptions) (v : Value) : Eval Extended := do
  match ← toNumber cfg v with
  | .inf s => return .inf s
  | n => return .finite n.intForBits

def snapToInteger (cfg : RealmOptions) (v : Value) (reject : Bool)
    (lo hi : Option Int) : Eval Int := do
  let n ← toNumber cfg v
  if !n.isFinite || (reject && !n.isIntegral) then return ← .raise .rangeError
  let z := n.intForBits
  if lo.any (z < ·) || hi.any (z > ·) then return ← .raise .rangeError
  return z

def toFixedSizeInteger (i : Extended) (signed : Bool) (width : Nat) (_ : 0 < width) : Int :=
  match i with
  | .inf _ => 0
  | .finite z =>
    let r := z % 2^width
    if signed ∧ r ≥ 2^(width-1) then r - 2^width else r

def fixedNumber (cfg : RealmOptions) (signed : Bool) (width : Nat) (h : 0 < width)
    (v : Value) : Eval Number := do
  return Number.ofInt (toFixedSizeInteger (← toIntegerOrInfinity cfg v) signed width h)
def toInt32 (cfg : RealmOptions) := fixedNumber cfg true 32 (by decide)
def toUint32 (cfg : RealmOptions) := fixedNumber cfg false 32 (by decide)
def toInt16 (cfg : RealmOptions) := fixedNumber cfg true 16 (by decide)
def toUint16 (cfg : RealmOptions) := fixedNumber cfg false 16 (by decide)
def toInt8 (cfg : RealmOptions) := fixedNumber cfg true 8 (by decide)
def toUint8 (cfg : RealmOptions) := fixedNumber cfg false 8 (by decide)

def toUint8Clamp (cfg : RealmOptions) (v : Value) : Eval Number := do
  match ← toNumber cfg v with
  | .inf false => return Number.ofInt 255
  | .finite false m => return Number.ofInt (min 255 (Number.roundEven (Number.ticks m) Number.scale) : Nat)
  | _ => return .zero

def toBigInt64 (cfg : RealmOptions) (v : Value) : Eval Int := do
  return toFixedSizeInteger (.finite (← toBigInt cfg v)) true 64 (by decide)
def toBigUint64 (cfg : RealmOptions) (v : Value) : Eval Int := do
  return toFixedSizeInteger (.finite (← toBigInt cfg v)) false 64 (by decide)

def Extended.clamp (len : Nat) : Extended → Nat
  | .inf true => 0
  | .inf false => len
  | .finite z => min len z.toNat

def toLength (cfg : RealmOptions) (v : Value) : Eval Number := do
  return Number.ofInt ((← toIntegerOrInfinity cfg v).clamp (2^53-1))

def toIndex (cfg : RealmOptions) (v : Value) : Eval Nat := do
  match ← toIntegerOrInfinity cfg v with
  | .finite z => if 0 ≤ z ∧ z < 2^53 then return z.toNat else .raise .rangeError
  | _ => .raise .rangeError

def toAbsoluteIndex (cfg : RealmOptions) (v : Value) (len : Nat) : Eval Extended := do
  match ← toIntegerOrInfinity cfg v with
  | .finite z => return .finite (if z < 0 then len + z else z)
  | i => return i

def toClampedIndex (cfg : RealmOptions) (v : Value) (len : Nat) : Eval Nat := do
  return (← toAbsoluteIndex cfg v len).clamp len

theorem fixed_residue (z : Int) (s : Bool) (w : Nat) (h : 0 < w) :
    toFixedSizeInteger (.finite z) s w h % 2^w = z % 2^w := by
  simp only [toFixedSizeInteger]
  split <;> simp

theorem fixed_twice (i : Extended) (s t : Bool) (w : Nat) (h : 0 < w) :
    toFixedSizeInteger (.finite (toFixedSizeInteger i s w h)) t w h =
    toFixedSizeInteger i t w h := by
  cases i with
  | finite z => 
    have aux : ∀ a b : Int, a % 2^w = b % 2^w →
        toFixedSizeInteger (.finite a) t w h = toFixedSizeInteger (.finite b) t w h := by
      intro a b he; simp [toFixedSizeInteger, he]
    exact aux _ _ (fixed_residue z s w h)
  | inf neg =>
    have hp : (0 : Int) < 2^(w-1) := Int.pow_pos (by decide)
    simp [toFixedSizeInteger]; omega
theorem toUint32_number (cfg : RealmOptions) (x : Number) :
    toUint32 cfg (.number x) = .done (Number.ofInt x.toUint32) := by
  cases x with
  | nan | inf => rfl
  | finite s m =>
    change Eval.done (Number.ofInt ((Number.finite s m).intForBits % 2^32)) = _
    rw [Number.toUint32,Number.bits,BitVec.toNat_ofInt]
    congr 2
    omega

theorem Eval.bind_bind {α β γ : Type} (p : Eval α) (g : α → Eval β) (f : β → Eval γ) :
    (p.bind g).bind f = p.bind (fun a => (g a).bind f) := by
  induction p <;> simp_all only [Eval.bind]

end Ecma262
