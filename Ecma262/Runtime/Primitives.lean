module

public import Ecma262.Runtime.StringMethods
public import Ecma262.Runtime.NumberFormatting

@[expose] public section

namespace Ecma262.Runtime

def Box.slot : Box → String
  | .number _ => "NumberData"
  | .boolean _ => "BooleanData"
  | .bigint _ => "BigIntData"
  | .symbol _ => "SymbolData"

def boxed (r : Realm) (target : ObjectId) (proto : Realm → ObjectId) (value : Box) :
    Program ObjectId := do
  let obj ← ordinaryCreateFromConstructor r target proto [value.slot]
  write obj {(← read obj).initializeSlots [value.slot] with primitive := some value}
  return obj

def booleanConstructor (r : Realm) (nt : Option ObjectId) (v : Value) : Program Value := do
  let b := v.toBoolean r.options.web
  let some ctor := nt | return .boolean b
  return .object (← boxed r ctor Realm.booleanProto (.boolean b))

def thisBooleanValue : Value → Program Bool
  | .boolean b => pure b
  | .object o => do
    let some (.boolean b) := (← read o).primitive | .raise .typeError
    return b
  | _ => .raise .typeError

def booleanToString (recv : Value) : Program Value := do
  return .string (if ← thisBooleanValue recv then lit "true" else lit "false")

def numberConstructor (r : Realm) (nt : Option ObjectId) (args : List Value) :
    Program Value := do
  let n ← match args with
    | [] => pure Number.zero
    | v :: _ => do
      match ← interpret (toNumeric r.options v) with
      | .bigint z => pure (Number.ofInt z)
      | .number x => pure x
  let some ctor := nt | return .number n
  return .object (← boxed r ctor Realm.numberProto (.number n))

def bigintConstructor (r : Realm) (v : Value) : Program Value := do
  let p ← interpret (toPrimitive r.options v .number)
  if let .number n := p.val then return .bigint (← interpret (numberToBigInt n))
  return .bigint (← interpret (toBigInt r.options p.val))

def thisBigIntValue : Value → Program Int
  | .bigint z => pure z
  | .object o => do
    let some (.bigint z) := (← read o).primitive | .raise .typeError
    return z
  | _ => .raise .typeError

def integerRadix (r : Realm) (v : Value) : Program Radix := do
  if v = .undefined then return decimal
  let z ← interpret (snapToInteger r.options v false (some 2) (some 36))
  if h : 2 ≤ z ∧ z ≤ 36 then return ⟨z.toNat,by omega⟩
  required none

def numberToString (r : Realm) (recv radix : Value) : Program Value := do
  let n ← thisNumberValue recv
  let base ← integerRadix r radix
  return .string (← Program.issue (.format n base)).val

def bigintToString (r : Realm) (recv radix : Value) : Program Value := do
  let z ← thisBigIntValue recv
  let base ← integerRadix r radix
  return .string (← Program.issue (.bigText z base)).val

def thisSymbolValue : Value → Program SymbolId
  | .symbol s => pure s
  | .object o => do
    let some (.symbol s) := (← read o).primitive | .raise .typeError
    return s
  | _ => .raise .typeError

def symbolConstructor (r : Realm) (arg : Value) : Program Value := do
  let desc ← if arg = .undefined then pure none else some <$> interpret (toJSString r.options arg)
  return .symbol (← Program.issue (.newSymbol desc))

def symbolFor (r : Realm) (v : Value) : Program Value := do
  let name ← interpret (toJSString r.options v)
  let entries ← Program.issue .registry
  if let some entry := entries.find? (fun e => e.key == name) then return .symbol entry.symbol
  let s ← Program.issue (.register name)
  return .symbol s

def keyForSymbol (s : SymbolId) : Program (Option JSString) := do
  let entries ← Program.issue .registry
  return (entries.find? (fun e => e.symbol == s)).map RegistryEntry.key

def symbolKeyFor (v : Value) : Program Value := do
  let .symbol s := v | .raise .typeError
  return ((← keyForSymbol s).map Value.string).getD .undefined

def canBeHeldWeakly : Value → Program Bool
  | .object _ => pure true
  | .symbol s => do return (← keyForSymbol s).isNone
  | _ => pure false

def symbolDescription (recv : Value) : Program Value := do
  let s ← thisSymbolValue recv
  return ((← Program.issue (.description s)).map Value.string).getD .undefined

def symbolToString (recv : Value) : Program Value := do
  return .string (← symbolDescriptiveString (← thisSymbolValue recv))

def wellKnownSymbols (r : Realm) : List (JSString × SymbolId × JSString) :=
  [(lit "asyncDispose", r.asyncDisposeSymbol,lit "Symbol.asyncDispose"),
   (lit "asyncIterator",r.asyncIteratorSymbol,lit "Symbol.asyncIterator"),
   (lit "dispose",r.disposeSymbol,lit "Symbol.dispose"),
   (lit "hasInstance",r.hasInstanceSymbol,lit "Symbol.hasInstance"),
   (lit "isConcatSpreadable",r.isConcatSpreadableSymbol,lit "Symbol.isConcatSpreadable"),
   (lit "iterator",r.iteratorSymbol,lit "Symbol.iterator"),
   (lit "match",r.matchSymbol,lit "Symbol.match"),
   (lit "matchAll",r.matchAllSymbol,lit "Symbol.matchAll"),
   (lit "replace",r.replaceSymbol,lit "Symbol.replace"),
   (lit "search",r.searchSymbol,lit "Symbol.search"),
   (lit "species",r.speciesSymbol,lit "Symbol.species"),
   (lit "split",r.splitSymbol,lit "Symbol.split"),
   (lit "toPrimitive",r.options.toPrimitiveSymbol,lit "Symbol.toPrimitive"),
   (lit "toStringTag",r.tagSymbol,lit "Symbol.toStringTag"),
   (lit "unscopables",r.unscopablesSymbol,lit "Symbol.unscopables")]

def numberConstants : List (JSString × Number) :=
  [(lit "EPSILON",.finite false ⟨971 * 2^52,by decide⟩),
   (lit "MAX_SAFE_INTEGER",Number.ofInt (2^53 - 1)),
   (lit "MAX_VALUE",.finite false ⟨2047 * 2^52 - 1,by decide⟩),
   (lit "MIN_SAFE_INTEGER",Number.ofInt (-(2^53 - 1))),
   (lit "MIN_VALUE",.finite false 1),
   (lit "NaN",.nan),(lit "NEGATIVE_INFINITY",.inf true),(lit "POSITIVE_INFINITY",.inf false)]

theorem anonymous_symbol_fresh (h : Heap) (s : SymbolId) (desc : Option JSString) :
    ¬ (h.addSymbol s desc).freshSymbol s := by simp [Heap.freshSymbol,Heap.addSymbol]

theorem no_argument_is_zero (r : Realm) :
    numberConstructor r none [] = .done (.number Number.zero) := rfl

theorem explicit_undefined_is_nan (r : Realm) :
    numberConstructor r none [.undefined] = .done (.number .nan) := rfl

theorem symbol_for_reuses (r : Realm) (h : Heap) (s : SymbolId) (key : JSString)
    (known : h.registry.find? (fun e => e.key == key) = some ⟨key,s⟩) :
    Runs δ h (symbolFor r (.string key)) h (.ok (.symbol s)) := by
  refine .step .registry ?_
  simp only [Program.bind,known]
  exact .done

theorem registered_not_weak (h : Heap) (s : SymbolId) (entry : RegistryEntry)
    (known : h.registry.find? (fun e => e.symbol == s) = some entry) :
    Runs δ h (canBeHeldWeakly (.symbol s)) h (.ok false) := by
  refine .step .registry ?_
  simp only [Program.bind,known]
  exact .done

end Ecma262.Runtime
