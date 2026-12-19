module

public import Ecma262.Number

@[expose] public section

namespace Ecma262
structure ObjectId where
  id : Nat
  deriving DecidableEq

structure SymbolId where
  id : Nat
  deriving DecidableEq

inductive Key where
  | str (s : JSString)
  | sym (s : SymbolId)
  deriving DecidableEq

inductive Value where
  | undefined | null
  | boolean (b : Bool)
  | string (s : JSString)
  | symbol (s : SymbolId)
  | number (x : Number)
  | bigint (z : Int)
  | object (o : ObjectId)
  deriving DecidableEq

inductive Kind where
  | undefined | null | boolean | string | symbol | number | bigint | object
  deriving DecidableEq

namespace Value
def kind : Value → Kind
  | .undefined => .undefined
  | .null => .null
  | .boolean _ => .boolean
  | .string _ => .string
  | .symbol _ => .symbol
  | .number _ => .number
  | .bigint _ => .bigint
  | .object _ => .object

def sameType (x y : Value) := decide (x.kind = y.kind)
def sameValue (x y : Value) := decide (x = y)
def sameValueNonNumber (x y : Value) (_ : sameType x y) (_ : x.kind ≠ .number) :=
  sameValue x y

def canonicalizeKeyedCollectionKey : Value → Value
  | .number x => .number x.canonical
  | x => x
def sameValueZero (x y : Value) :=
  sameValue x.canonicalizeKeyedCollectionKey y.canonicalizeKeyedCollectionKey
def isStrictlyEqual (x y : Value) : Bool :=
  match x, y with
  | .number a, .number b => a.equal b
  | _, _ => sameValue x y

structure WebCompat where
  enabled : Bool
  hasIsHTMLDDA : ObjectId → Bool

def toBoolean (web : WebCompat) : Value → Bool
  | .undefined | .null => false
  | .boolean b => b
  | .number n => !n.isZero && !n.isNaN
  | .bigint n => n != 0
  | .string s => !s.val.isEmpty
  | .object o => !(web.enabled && web.hasIsHTMLDDA o)
  | .symbol _ => true

def requireObjectCoercible (x : Value) : Result Unit :=
  match x with
  | .null | .undefined => .error .typeError
  | _ => .ok ()

theorem canonical_idempotent (x : Value) :
    x.canonicalizeKeyedCollectionKey.canonicalizeKeyedCollectionKey =
    x.canonicalizeKeyedCollectionKey := by
  cases x <;> simp [canonicalizeKeyedCollectionKey, Number.canonical_idempotent]

theorem key_equivalence (x y : Value) : sameValueZero x y = true ↔
    x.canonicalizeKeyedCollectionKey = y.canonicalizeKeyedCollectionKey := by
  simp [sameValueZero, sameValue]

theorem strict_self (x : Value) : isStrictlyEqual x x = false ↔ x = .number .nan := by
  cases x with
  | number n => cases n <;> simp [isStrictlyEqual, Number.equal, Number.isNaN,
                                  Number.sameValueZero, Number.sameValue]
  | _ => simp [isStrictlyEqual, sameValue]
end Value

/-- Empty is distinct from a normal completion carrying undefined. Throws
and returns carry a value and never have a target. -/
inductive Completion where
  | normal (value : Option Value)
  | throw (value : Value)
  | returnValue (value : Value)
  | breakLoop (value : Option Value) (target : Option JSString)
  | continueLoop (value : Option Value) (target : Option JSString)
  deriving DecidableEq

namespace Completion
def updateEmpty (c : Completion) (v : Value) : Completion :=
  match c with
  | .normal none => .normal (some v)
  | .breakLoop none t => .breakLoop (some v) t
  | .continueLoop none t => .continueLoop (some v) t
  | x => x

def loopContinues (c : Completion) (labels : List JSString) : Bool :=
  match c with
  | .normal _ | .continueLoop _ none => true
  | .continueLoop _ (some l) => labels.contains l
  | _ => false

def value : Completion → Option Value
  | .normal v | .breakLoop v _ | .continueLoop v _ => v
  | .throw v | .returnValue v => some v

theorem update_fills (c : Completion) (v : Value) :
    (c.updateEmpty v).value = some (c.value.getD v) := by
  cases c with
  | normal x | breakLoop x _ | continueLoop x _ => cases x <;> rfl
  | _ => rfl
end Completion
end Ecma262
