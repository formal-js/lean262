module

public import Ecma262.Runtime.ArrayMethod
public import Ecma262.Runtime.Keyed

@[expose] public section

namespace Ecma262.Runtime
namespace ArrayFn

def number (k : Nat) : Value := .number (Number.ofInt k)
def missingIndex : Value := .number (Number.ofInt (-1))

/-- Take the length snapshot once. Subsequent operations read the live object at
each index, even when a callback or a proxy changes its length. -/
def receiver (r : Realm) (recv : Value) : Program (ObjectId × Nat) := do
  let obj ← toObject r recv
  return (obj, ← lengthOfArrayLike r obj)

def inRange (length : Nat) : Extended → Option Nat
  | .inf _ => none
  | .finite z => if 0 ≤ z ∧ z < length then some z.toNat else none

def getAt (r : Realm) (recv index : Value) : Program Value := do
  let (obj,length) ← receiver r recv
  let some k := inRange length (← interpret (toAbsoluteIndex r.options index length)) |
    return .undefined
  get obj (← indexKey k)

def isConcatSpreadable (r : Realm) (x : Value) : Program Bool := do
  let .object obj := x | return false
  let spreadable ← get obj (.sym r.isConcatSpreadableSymbol)
  if spreadable ≠ .undefined then return spreadable.toBoolean r.options.web
  isArray x

def setLength (obj : ObjectId) (n : Nat) := set obj lengthKey (number n) true

/-- Copy only present properties. The destination advances for each source
index, including missing properties. -/
def copySparse (source target : ObjectId) (start dest count : Nat) : Program Unit := do
  for i in [:count] do
    let k ← indexKey (start + i)
    if ← hasProperty source k then
      let value ← get source k
      createDataPropertyOrThrow target (← indexKey (dest + i)) value

def concat (r : Realm) (recv : Value) (items : List Value) : Program Value := do
  let obj ← toObject r recv
  let array ← arraySpeciesCreate r obj 0
  let mut nextIndex := 0
  for item in Value.object obj :: items do
    if ← isConcatSpreadable r item then
      let .object source := item | return ← required none
      let len ← lengthOfArrayLike r source
      if nextIndex + len > 2^53 - 1 then return ← .raise .typeError
      copySparse source array 0 nextIndex len
      nextIndex := nextIndex + len
    else
      if nextIndex ≥ 2^53 - 1 then return ← .raise .typeError
      createDataPropertyOrThrow array (← indexKey nextIndex) item
      nextIndex := nextIndex + 1
  setLength array nextIndex
  return .object array

def clamped (r : Realm) (x : Value) (length : Nat) :=
  interpret (toClampedIndex r.options x length)

def finalIndex (r : Realm) (stop : Value) (length : Nat) : Program Nat :=
  if stop = .undefined then pure length else clamped r stop length

/-- A missing source property requires a deletion at the destination, including
when both the source and destination are holes. This is observable via proxies. -/
def move (obj : ObjectId) (source dest : Nat) : Program Unit := do
  let src ← indexKey source
  let dst ← indexKey dest
  if ← hasProperty obj src then set obj dst (← get obj src) true
  else deletePropertyOrThrow obj dst

def copyWithin (r : Realm) (recv target start stop : Value) : Program Value := do
  let (obj,len) ← receiver r recv
  let dest ← clamped r target len
  let src ← clamped r start len
  let last ← finalIndex r stop len
  let count := min (last - src) (len - dest)
  let backwards := decide (src < dest ∧ dest < src + count)
  for i in [:count] do
    let offset := if backwards then count - i - 1 else i
    move obj (src + offset) (dest + offset)
  return .object obj

def fill (r : Realm) (recv value start stop : Value) : Program Value := do
  let (obj,len) ← receiver r recv
  let first ← clamped r start len
  let last ← finalIndex r stop len
  for i in [first:last] do set obj (← indexKey i) value true
  return .object obj

def checkCallback (callback : Value) : Program Unit := do
  unless ← isCallable callback do .raise .typeError

def callbackAt (callback thisArg : Value) (obj : ObjectId) (k : Nat) (v : Value) :=
  call callback thisArg [v,number k,.object obj]

/-- The identity of the quantifier is also the required truth value for
continuing. Both every and some skip absent properties. -/
def quantify (r : Realm) (all : Bool) (recv callback thisArg : Value) : Program Value := do
  let (obj,len) ← receiver r recv
  checkCallback callback
  for i in [:len] do
    let k ← indexKey i
    if ← hasProperty obj k then
      let answer ← callbackAt callback thisArg obj i (← get obj k)
      if answer.toBoolean r.options.web != all then return .boolean (!all)
  return .boolean all

def forEach (r : Realm) (recv callback thisArg : Value) : Program Value := do
  let (obj,len) ← receiver r recv
  checkCallback callback
  for i in [:len] do
    let k ← indexKey i
    if ← hasProperty obj k then
      let _ ← callbackAt callback thisArg obj i (← get obj k)
  return .undefined

def filter (r : Realm) (recv callback thisArg : Value) : Program Value := do
  let (obj,len) ← receiver r recv
  checkCallback callback
  let array ← arraySpeciesCreate r obj 0
  let mut next := 0
  for i in [:len] do
    let k ← indexKey i
    if ← hasProperty obj k then
      let v ← get obj k
      let answer ← callbackAt callback thisArg obj i v
      if answer.toBoolean r.options.web then
        createDataPropertyOrThrow array (← indexKey next) v
        next := next + 1
  return .object array

def map (r : Realm) (recv callback thisArg : Value) : Program Value := do
  let (obj,len) ← receiver r recv
  checkCallback callback
  let array ← arraySpeciesCreate r obj len
  for i in [:len] do
    let k ← indexKey i
    if ← hasProperty obj k then
      let mapped ← callbackAt callback thisArg obj i (← get obj k)
      createDataPropertyOrThrow array k mapped
  return .object array

structure FindRecord where
  index : Number
  value : Value

def findViaPredicate (r : Realm) (obj : ObjectId) (len : Nat) (descending : Bool)
    (predicate thisArg : Value) : Program FindRecord := do
  checkCallback predicate
  for offset in [:len] do
    let i := if descending then len - offset - 1 else offset
    let v ← get obj (← indexKey i)
    let answer ← callbackAt predicate thisArg obj i v
    if answer.toBoolean r.options.web then return ⟨Number.ofInt i,v⟩
  return ⟨Number.ofInt (-1),.undefined⟩

def find (r : Realm) (descending wantIndex : Bool) (recv predicate thisArg : Value) :
    Program Value := do
  let (obj,len) ← receiver r recv
  let found ← findViaPredicate r obj len descending predicate thisArg
  if wantIndex then return .number found.index
  return found.value

def includes (r : Realm) (recv search fromIndex : Value) : Program Value := do
  let (obj,len) ← receiver r recv
  if len = 0 then return .boolean false
  let start ← clamped r fromIndex len
  for i in [start:len] do
    let v ← get obj (← indexKey i)
    if search.sameValueZero v then return .boolean true
  return .boolean false

def indexOf (r : Realm) (recv search fromIndex : Value) : Program Value := do
  let (obj,len) ← receiver r recv
  if len = 0 then return missingIndex
  let start ← clamped r fromIndex len
  for i in [start:len] do
    let k ← indexKey i
    if ← hasProperty obj k then
      if search.isStrictlyEqual (← get obj k) then return number i
  return missingIndex

/-- Number of indices in the descending search, including the start point.
A negative absolute index means the search is empty. -/
def reverseCount (len : Nat) : Extended → Nat
  | .inf true => 0
  | .inf false => len
  | .finite z => min len (z + 1).toNat

def lastIndexOf (r : Realm) (recv search : Value) (fromIndex : Option Value) :
    Program Value := do
  let (obj,len) ← receiver r recv
  if len = 0 then return missingIndex
  let count ← match fromIndex with
    | none => pure len
    | some v => do pure (reverseCount len (← interpret (toAbsoluteIndex r.options v len)))
  for offset in [:count] do
    let i := count - offset - 1
    let k ← indexKey i
    if ← hasProperty obj k then
      if search.isStrictlyEqual (← get obj k) then return number i
  return missingIndex

/-- None represents an absent initial argument. Some undefined is a supplied
initial value and therefore receives a callback at the first present index. -/
def reducePresent (obj : ObjectId) (len : Nat) (descending : Bool)
    (callback : Value) (initial : Option Value) : Program Value := do
  let mut accumulator := initial
  for offset in [:len] do
    let i := if descending then len - offset - 1 else offset
    let k ← indexKey i
    if ← hasProperty obj k then
      let v ← get obj k
      match accumulator with
      | none => accumulator := some v
      | some a => accumulator := some (← call callback .undefined [a,v,number i,.object obj])
  let some result := accumulator | .raise .typeError
  return result

def reduce (r : Realm) (descending : Bool) (recv callback : Value) (initial : Option Value) :
    Program Value := do
  let (obj,len) ← receiver r recv
  checkCallback callback
  reducePresent obj len descending callback initial

inductive Depth where
  | finite (n : Nat)
  | infinite
  deriving DecidableEq

def Depth.step : Depth → Option Depth
  | .infinite => some .infinite
  | .finite 0 => none
  | .finite (n+1) => some (.finite n)

def Depth.ofExtended : Extended → Depth
  | .inf true => .finite 0
  | .inf false => .infinite
  | .finite z => .finite z.toNat

structure Frame where
  source : ObjectId
  len : Nat
  depth : Depth
  mapper : Option (Value × Value) := none
  index : Nat := 0

/-- A frame retains its source length, remaining depth and next index. Nested
frames never inherit the flatMap callback. A cyclic array with infinite depth
may generate an unbounded stack via the runtime's loop relation. -/
def flattenStep (r : Realm) (target : ObjectId) (state : Nat × List Frame) :
    Program ((Nat × List Frame) ⊕ Nat) := do
  let (out,stack) := state
  let frame :: rest := stack | return .inr out
  if frame.index ≥ frame.len then return .inl (out,rest)
  let resume := {frame with index := frame.index + 1} :: rest
  let k ← indexKey frame.index
  unless ← hasProperty frame.source k do return .inl (out,resume)
  let v ← get frame.source k
  let element ← match frame.mapper with
    | some (mapper,thisArg) => callbackAt mapper thisArg frame.source frame.index v
    | none => pure v
  if let some depth := frame.depth.step then
    if ← isArray element then
      let .object inner := element | return ← required none
      let len ← lengthOfArrayLike r inner
      return .inl (out,{source := inner,len,depth} :: resume)
  if out ≥ 2^53 - 1 then return ← .raise .typeError
  createDataPropertyOrThrow target (← indexKey out) element
  return .inl (out + 1,resume)

def flattenIntoArray (r : Realm) (target source : ObjectId) (len start : Nat) (depth : Depth)
    (mapper : Option (Value × Value) := none) : Program Nat :=
  Program.repeatFrom (start,[{source,len,depth,mapper}]) (flattenStep r target)

def flat (r : Realm) (recv depth : Value) : Program Value := do
  let (obj,len) ← receiver r recv
  let d ← if depth = .undefined then pure (Depth.finite 1) else do
    pure (Depth.ofExtended (← interpret (toIntegerOrInfinity r.options depth)))
  let a ← arraySpeciesCreate r obj 0
  let _ ← flattenIntoArray r a obj len 0 d
  return .object a

def flatMap (r : Realm) (recv mapper thisArg : Value) : Program Value := do
  let (obj,len) ← receiver r recv
  checkCallback mapper
  let a ← arraySpeciesCreate r obj 0
  let _ ← flattenIntoArray r a obj len 0 (.finite 1) (some (mapper,thisArg))
  return .object a

def joinIndexedProperties (r : Realm) (obj : ObjectId) (len : Nat) (sep : JSString)
    (method : Option Key := none) (args : List Value := []) : Program JSString := do
  let mut result := JSString.empty
  for k in [:len] do
    if k > 0 then result ← buildString (result.val ++ sep.val)
    let element ← get obj (← indexKey k)
    if element ≠ .undefined ∧ element ≠ .null then
      let v ← match method with
        | some name => invokeValue r element name args
        | none => pure element
      let s ← interpret (toJSString r.options v)
      result ← buildString (result.val ++ s.val)
  return result

def toLocaleString (r : Realm) (recv : Value) : Program Value := do
  let (obj,len) ← receiver r recv
  return .string (← joinIndexedProperties r obj len r.localizedListSeparator (some (key "toLocaleString")))

def join (r : Realm) (recv separator : Value) : Program Value := do
  let (obj,len) ← receiver r recv
  let sep ← if separator = .undefined then pure (lit ",") else interpret (toJSString r.options separator)
  return .string (← joinIndexedProperties r obj len sep)

def pop (r : Realm) (recv : Value) : Program Value := do
  let (obj,len) ← receiver r recv
  if len = 0 then
    setLength obj 0
    return .undefined
  let last ← indexKey (len - 1)
  let v ← get obj last
  deletePropertyOrThrow obj last
  setLength obj (len - 1)
  return v

def writeItems (obj : ObjectId) (start : Nat) (items : List Value) : Program Unit := do
  for (item,i) in items.zipIdx do set obj (← indexKey (start+i)) item true

def push (r : Realm) (recv : Value) (items : List Value) : Program Value := do
  let (obj,len) ← receiver r recv
  if len + items.length > 2^53 - 1 then return ← .raise .typeError
  writeItems obj len items
  setLength obj (len + items.length)
  return number (len + items.length)

def shift (r : Realm) (recv : Value) : Program Value := do
  let (obj,len) ← receiver r recv
  if len = 0 then
    setLength obj 0
    return .undefined
  let first ← get obj (key "0")
  for k in [1:len] do move obj k (k-1)
  deletePropertyOrThrow obj (← indexKey (len-1))
  setLength obj (len-1)
  return first

def unshift (r : Realm) (recv : Value) (items : List Value) : Program Value := do
  let (obj,len) ← receiver r recv
  if items.length > 0 then
    if len + items.length > 2^53 - 1 then return ← .raise .typeError
    for i in [:len] do
      let source := len - i - 1
      move obj source (source + items.length)
    writeItems obj 0 items
  setLength obj (len + items.length)
  return number (len + items.length)

def readPresent (obj : ObjectId) (k : Key) : Program (Option Value) := do
  if ← hasProperty obj k then return some (← get obj k)
  return none

def reverse (r : Realm) (recv : Value) : Program Value := do
  let (obj,len) ← receiver r recv
  for i in [:len/2] do
    let upper ← indexKey (len - i - 1)
    let lower ← indexKey i
    let lo ← readPresent obj lower
    let hi ← readPresent obj upper
    match lo,hi with
    | some a,some b => set obj lower b true; set obj upper a true
    | none,some b => set obj lower b true; deletePropertyOrThrow obj upper
    | some a,none => deletePropertyOrThrow obj lower; set obj upper a true
    | none,none => pure ()
  return .object obj

def toReversed (r : Realm) (recv : Value) : Program Value := do
  let (obj,len) ← receiver r recv
  let a ← arrayCreate r len
  for i in [:len] do
    let src ← indexKey (len - i - 1)
    let dest ← indexKey i
    createDataPropertyOrThrow a dest (← get obj src)
  return .object a

def replaceAt (r : Realm) (recv index value : Value) : Program Value := do
  let (obj,len) ← receiver r recv
  let some pos := inRange len (← interpret (toAbsoluteIndex r.options index len)) |
    return ← .raise .rangeError
  let a ← arrayCreate r len
  for i in [:len] do
    let k ← indexKey i
    let v ← if i = pos then pure value else get obj k
    createDataPropertyOrThrow a k v
  return .object a

def slice (r : Realm) (recv start stop : Value) : Program Value := do
  let (obj,len) ← receiver r recv
  let first ← clamped r start len
  let last ← finalIndex r stop len
  let n := last - first
  let a ← arraySpeciesCreate r obj n
  copySparse obj a first 0 n
  setLength a n
  return .object a

/-- Omitted arguments have distinct meanings in splice and toSpliced.
In particular, [undefined] requests deletion of the entire array. -/
def spliceCounts (r : Realm) (len : Nat) (args : List Value) : Program (Nat × Nat) := do
  let start ← clamped r (argument args 0) len
  match args with
  | [] => return (start,0)
  | [_] => return (start,len - start)
  | _ :: count :: _ =>
    let n ← interpret (toIntegerOrInfinity r.options count)
    return (start,n.clamp (len - start))

def splice (r : Realm) (recv : Value) (args : List Value) : Program Value := do
  let (obj,len) ← receiver r recv
  let (start,removed) ← spliceCounts r len args
  let items := args.drop 2
  let count := items.length
  let newLen := len + count - removed
  if newLen > 2^53 - 1 then return ← .raise .typeError
  let deleted ← arraySpeciesCreate r obj removed
  copySparse obj deleted start 0 removed
  setLength deleted removed
  if count < removed then
    for k in [start:len-removed] do move obj (k + removed) (k + count)
    for i in [:len-newLen] do deletePropertyOrThrow obj (← indexKey (len-i-1))
  else if count > removed then
    for i in [:len-removed-start] do
      let k := len - removed - i - 1
      move obj (k + removed) (k + count)
  writeItems obj start items
  setLength obj newLen
  return .object deleted

def toSpliced (r : Realm) (recv : Value) (args : List Value) : Program Value := do
  let (obj,len) ← receiver r recv
  let (start,skipped) ← spliceCounts r len args
  let items := args.drop 2
  let newLen := len + items.length - skipped
  if newLen > 2^53 - 1 then return ← .raise .typeError
  let a ← arrayCreate r newLen
  for i in [:start] do
    let k ← indexKey i
    createDataPropertyOrThrow a k (← get obj k)
  for (v,i) in items.zipIdx do createDataPropertyOrThrow a (← indexKey (start + i)) v
  for i in [:len-start-skipped] do
    let dest ← indexKey (start + items.length + i)
    let src ← indexKey (start + skipped + i)
    createDataPropertyOrThrow a dest (← get obj src)
  return .object a

end ArrayFn

def arrayMethod (r : Realm) (m : ArrayMethod) (recv : Value) (args : List Value) :
    Program Value :=
  let a := argument args 0
  let b := argument args 1
  let c := argument args 2
  match m with
  | .getAt => ArrayFn.getAt r recv a
  | .concat => ArrayFn.concat r recv args
  | .copyWithin => ArrayFn.copyWithin r recv a b c
  | .every => ArrayFn.quantify r true recv a b
  | .fill => ArrayFn.fill r recv a b c
  | .filter => ArrayFn.filter r recv a b
  | .find => ArrayFn.find r false false recv a b
  | .findIndex => ArrayFn.find r false true recv a b
  | .findLast => ArrayFn.find r true false recv a b
  | .findLastIndex => ArrayFn.find r true true recv a b
  | .flat => ArrayFn.flat r recv a
  | .flatMap => ArrayFn.flatMap r recv a b
  | .forEach => ArrayFn.forEach r recv a b
  | .includes => ArrayFn.includes r recv a b
  | .indexOf => ArrayFn.indexOf r recv a b
  | .toLocaleString => ArrayFn.toLocaleString r recv
  | .join => ArrayFn.join r recv a
  | .lastIndexOf => ArrayFn.lastIndexOf r recv a args[1]?
  | .map => ArrayFn.map r recv a b
  | .pop => ArrayFn.pop r recv
  | .push => ArrayFn.push r recv args
  | .reduce => ArrayFn.reduce r false recv a args[1]?
  | .reduceRight => ArrayFn.reduce r true recv a args[1]?
  | .reverse => ArrayFn.reverse r recv
  | .shift => ArrayFn.shift r recv
  | .slice => ArrayFn.slice r recv a b
  | .some => ArrayFn.quantify r false recv a b
  | .splice => ArrayFn.splice r recv args
  | .toReversed => ArrayFn.toReversed r recv
  | .toSpliced => ArrayFn.toSpliced r recv args
  | .unshift => ArrayFn.unshift r recv args
  | .replaceAt => ArrayFn.replaceAt r recv a b

def arrayMethods : List (JSString × Nat × ArrayMethod) := [
  (lit "at",1,.getAt), (lit "concat",1,.concat), (lit "copyWithin",2,.copyWithin),
  (lit "every",1,.every), (lit "fill",1,.fill), (lit "filter",1,.filter),
  (lit "find",1,.find), (lit "findIndex",1,.findIndex), (lit "findLast",1,.findLast),
  (lit "findLastIndex",1,.findLastIndex), (lit "flat",0,.flat), (lit "flatMap",1,.flatMap),
  (lit "forEach",1,.forEach), (lit "includes",1,.includes), (lit "indexOf",1,.indexOf),
  (lit "join",1,.join), (lit "lastIndexOf",1,.lastIndexOf), (lit "map",1,.map),
  (lit "pop",0,.pop), (lit "push",1,.push), (lit "reduce",1,.reduce),
  (lit "reduceRight",1,.reduceRight), (lit "reverse",0,.reverse), (lit "shift",0,.shift),
  (lit "slice",2,.slice), (lit "some",1,.some), (lit "splice",2,.splice),
  (lit "toLocaleString",0,.toLocaleString), (lit "toReversed",0,.toReversed), (lit "toSpliced",2,.toSpliced), (lit "unshift",1,.unshift),
  (lit "with",2,.replaceAt)]

end Ecma262.Runtime
