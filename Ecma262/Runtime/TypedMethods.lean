module

public import Ecma262.Runtime.TypedMethodIds
public import Ecma262.Runtime.TypedOrdering
public import Ecma262.Runtime.TypedArray
public import Ecma262.Runtime.ArrayMethods
public import Ecma262.Runtime.Array
public import Ecma262.Runtime.ArrayBuffer

@[expose] public section

namespace Ecma262.Runtime
namespace TypedFn

def getElement (obj : ObjectId) (k : Nat) := typedArrayGetElement obj (Number.ofInt k)

def setElement (r : Realm) (obj : ObjectId) (k : Nat) (value : Value) :=
  typedArraySetElement r obj (Number.ofInt k) value

def writeList (r : Realm) (obj : ObjectId) (items : List Value) : Program Value := do
  for (v,k) in items.zipIdx do setElement r obj k v
  return .object obj

def createLength (ctor : ObjectId) (len : Nat) : Program ObjectId :=
  typedArrayCreateFromConstructor ctor [ArrayFn.number len]

def fromSource (r : Realm) (recv source mapper thisArg : Value) : Program Value := do
  unless ← isConstructor recv do return ← .raise .typeError
  let ctor ← requireObject recv
  unless mapper = .undefined do ArrayFn.checkCallback mapper
  if let some method ← getMethod r source (.sym r.iteratorSymbol) then
    let iter ← getIteratorFromMethod source method
    let items ← iter.toList r
    let target ← createLength ctor items.length
    for (v,k) in items.zipIdx do
      setElement r target k (← arrayFromMap mapper thisArg v k)
    return .object target
  let arrayLike ← toObject r source
  let length ← lengthOfArrayLike r arrayLike
  let target ← createLength ctor length
  for k in [:length] do
    let v ← get arrayLike (← indexKey k)
    setElement r target k (← arrayFromMap mapper thisArg v k)
  return .object target

def ofItems (r : Realm) (recv : Value) (items : List Value) : Program Value := do
  unless ← isConstructor recv do return ← .raise .typeError
  let ctor ← requireObject recv
  writeList r (← createLength ctor items.length) items

def buffer (recv : Value) : Program Value := do
  let cell ← read (← requireObject recv)
  if let some view := cell.typedArray then return .object view.buffer
  if cell.pendingTyped.isSome || cell.undefinedSlots.contains "TypedArrayName" then
    return .undefined
  .raise .typeError

def measure (recv : Value) (field : TypedWitness → Nat) : Program Value := do
  let obj ← requireObject recv
  let _ ← typedArraySlots obj
  let record ← makeTypedArrayWithBufferWitnessRecord obj .sc
  if record.outOfBounds then return .number .zero
  return ArrayFn.number (field record)

def tag (recv : Value) : Program Value := do
  let .object obj := recv | return .undefined
  let cell ← read obj
  if let some view := cell.typedArray then return .string (typedArrayName view.element)
  let some element := cell.pendingTyped | return .undefined
  return .string (typedArrayName element)

def getAt (r : Realm) (recv index : Value) : Program Value := do
  let w ← validateTypedArray recv .sc
  let some k := ArrayFn.inRange w.length (← interpret (toAbsoluteIndex r.options index w.length)) |
    return .undefined
  getElement w.obj k

def iter (r : Realm) (recv : Value) (kind : Collections.IterKind) : Program Value := do
  let w ← validateTypedArray recv .sc
  return .object (← createArrayIterator r w.obj kind)

/-- The length snapshot controls the number of iterations. Each GetElement
still checks the then-current view, even after intervening user code. -/
def quantify (r : Realm) (all : Bool) (recv callback thisArg : Value) : Program Value := do
  let w ← validateTypedArray recv .sc
  ArrayFn.checkCallback callback
  for k in [:w.length] do
    let answer ← ArrayFn.callbackAt callback thisArg w.obj k (← getElement w.obj k)
    if answer.toBoolean r.options.web != all then return .boolean (!all)
  return .boolean all

def forEach (recv callback thisArg : Value) : Program Value := do
  let w ← validateTypedArray recv .sc
  ArrayFn.checkCallback callback
  for k in [:w.length] do
    let _ ← ArrayFn.callbackAt callback thisArg w.obj k (← getElement w.obj k)
  return .undefined

def map (r : Realm) (recv callback thisArg : Value) : Program Value := do
  let w ← validateTypedArray recv .sc
  ArrayFn.checkCallback callback
  let result ← typedArraySpeciesCreate r w.obj [ArrayFn.number w.length]
  for k in [:w.length] do
    let mapped ← ArrayFn.callbackAt callback thisArg w.obj k (← getElement w.obj k)
    setElement r result k mapped
  return .object result

def filter (r : Realm) (recv callback thisArg : Value) : Program Value := do
  let w ← validateTypedArray recv .sc
  ArrayFn.checkCallback callback
  let mut kept := []
  for k in [:w.length] do
    let v ← getElement w.obj k
    let selected ← ArrayFn.callbackAt callback thisArg w.obj k v
    if selected.toBoolean r.options.web then kept := v :: kept
  let result ← typedArraySpeciesCreate r w.obj [ArrayFn.number kept.length]
  writeList r result kept.reverse

def reduce (descending : Bool) (recv callback : Value) (initial : Option Value) :
    Program Value := do
  let w ← validateTypedArray recv .sc
  ArrayFn.checkCallback callback
  let mut acc := initial
  for offset in [:w.length] do
    let k := if descending then w.length - offset - 1 else offset
    let v ← getElement w.obj k
    match acc with
    | none => acc := some v
    | some a => acc := some (← call callback .undefined [a,v,ArrayFn.number k,.object w.obj])
  let some answer := acc | .raise .typeError
  return answer

def find (r : Realm) (descending wantIndex : Bool) (recv predicate thisArg : Value) :
    Program Value := do
  let w ← validateTypedArray recv .sc
  let recd ← ArrayFn.findViaPredicate r w.obj w.length descending predicate thisArg
  return if wantIndex then .number recd.index else recd.value

def includes (r : Realm) (recv search fromIndex : Value) : Program Value := do
  let w ← validateTypedArray recv .sc
  if w.length = 0 then return .boolean false
  let start ← ArrayFn.clamped r fromIndex w.length
  for k in [start:w.length] do
    if search.sameValueZero (← getElement w.obj k) then return .boolean true
  return .boolean false

def indexOf (r : Realm) (recv search fromIndex : Value) : Program Value := do
  let w ← validateTypedArray recv .sc
  if w.length = 0 then return ArrayFn.missingIndex
  let start ← ArrayFn.clamped r fromIndex w.length
  for k in [start:w.length] do
    if ← hasProperty w.obj (← indexKey k) then
      if search.isStrictlyEqual (← getElement w.obj k) then return ArrayFn.number k
  return ArrayFn.missingIndex

def lastIndexOf (r : Realm) (recv search : Value) (fromIndex : Option Value) : Program Value := do
  let w ← validateTypedArray recv .sc
  if w.length = 0 then return ArrayFn.missingIndex
  let count ← match fromIndex with
    | none => pure w.length
    | some v => do
      pure (ArrayFn.reverseCount w.length (← interpret (toAbsoluteIndex r.options v w.length)))
  for offset in [:count] do
    let k := count - offset - 1
    if ← hasProperty w.obj (← indexKey k) then
      if search.isStrictlyEqual (← getElement w.obj k) then return ArrayFn.number k
  return ArrayFn.missingIndex

def join (r : Realm) (recv separator : Value) : Program Value := do
  let w ← validateTypedArray recv .sc
  let sep ← if separator = .undefined then pure (lit ",") else interpret (toJSString r.options separator)
  return .string (← ArrayFn.joinIndexedProperties r w.obj w.length sep)

/-- ECMA-262's algorithm for a host without ECMA-402. -/
def toLocaleString (r : Realm) (recv : Value) : Program Value := do
  let w ← validateTypedArray recv .sc
  return .string (← ArrayFn.joinIndexedProperties r w.obj w.length r.localizedListSeparator
    (some (key "toLocaleString")))

def reverse (r : Realm) (recv : Value) : Program Value := do
  let w ← validateTypedArray recv .sc
  for lower in [:w.length/2] do
    let upper := w.length - lower - 1
    let a ← getElement w.obj lower
    let b ← getElement w.obj upper
    setElement r w.obj lower b
    setElement r w.obj upper a
  return recv

def toReversed (r : Realm) (recv : Value) : Program Value := do
  let w ← validateTypedArray recv .sc
  let result ← typedArrayCreateSameType r w.obj w.length
  for k in [:w.length] do setElement r result k (← getElement w.obj (w.length-k-1))
  return .object result

def absoluteNumber : Extended → Number
  | .finite z => Number.ofInt z
  | .inf neg => .inf neg

def replaceAt (r : Realm) (recv index value : Value) : Program Value := do
  let w ← validateTypedArray recv .sc
  let actual ← interpret (toAbsoluteIndex r.options index w.length)
  let numeric ← typedArrayConvert r w.view.element value
  unless ← isValidIntegerIndex w.obj (absoluteNumber actual) do return ← .raise .rangeError
  let result ← typedArrayCreateSameType r w.obj w.length
  for k in [:w.length] do
    let v ← if actual = .finite k then pure (typedValue numeric) else getElement w.obj k
    setElement r result k v
  return .object result

def fill (r : Realm) (recv value start stop : Value) : Program Value := do
  let w ← validateTypedArray recv .sc
  let v ← typedArrayConvert r w.view.element value
  let first ← ArrayFn.clamped r start w.length
  let last ← ArrayFn.finalIndex r stop w.length
  let updated ← validateTypedArrayBounds w.obj .sc
  for k in [first:min last updated.length] do setElement r w.obj k (typedValue v)
  return recv

/-- Use individual unordered byte accesses, including on shared memory.
Same-element copies must preserve the backing bits of a NaN. -/
def copyBytes (src dst : ObjectId) (first dest count : Nat) (backwards : Bool) : Program Unit := do
  for i in [:count] do
    let offset := if backwards then count-i-1 else i
    let byte ← getValueFromBuffer src (first + offset) .u8 true .unordered
    setValueInBuffer dst (dest + offset) .u8 byte true .unordered

def copyWithin (r : Realm) (recv target start stop : Value) : Program Value := do
  let w ← validateTypedArray recv .sc
  let dest ← ArrayFn.clamped r target w.length
  let first ← ArrayFn.clamped r start w.length
  let last ← ArrayFn.finalIndex r stop w.length
  let count := min (last - first) (w.length - dest)
  if count > 0 then
    let after ← validateTypedArrayBounds w.obj .sc
    let remaining := min count (min (after.length - first) (after.length - dest))
    let dst := typedPosition w.view dest
    let src := typedPosition w.view first
    let bytes := remaining * w.view.element.size
    copyBytes w.view.buffer w.view.buffer src dst bytes (decide (src < dst ∧ dst < src + bytes))
  return recv

def slice (r : Realm) (recv start stop : Value) : Program Value := do
  let w ← validateTypedArray recv .sc
  let first ← ArrayFn.clamped r start w.length
  let last ← ArrayFn.finalIndex r stop w.length
  let count := last - first
  let result ← typedArraySpeciesCreate r w.obj [ArrayFn.number count]
  if count > 0 then
    let after ← validateTypedArrayBounds w.obj .sc
    let finalIndex := min last after.length
    let dst ← typedArraySlots result
    if w.view.element == dst.element then
      copyBytes w.view.buffer dst.buffer (typedPosition w.view first) dst.byteOffset
        ((finalIndex - first) * w.view.element.size) false
    else
      for k in [first:finalIndex] do setElement r result (k-first) (← getElement w.obj k)
  return .object result

def subarray (r : Realm) (recv start stop : Value) : Program Value := do
  let obj ← requireObject recv
  let view ← typedArraySlots obj
  let w ← makeTypedArrayWithBufferWitnessRecord obj .sc
  let len := if w.outOfBounds then 0 else w.length
  let first ← ArrayFn.clamped r start len
  let args := [Value.object view.buffer,ArrayFn.number (typedPosition view first)]
  if view.arrayLength.isNone && stop == .undefined then
    return .object (← typedArraySpeciesCreate r obj args)
  let last ← ArrayFn.finalIndex r stop len
  return .object (← typedArraySpeciesCreate r obj (args ++ [ArrayFn.number (last - first)]))

/-- The first check rejects negative offsets. Positive infinity survives
until both lengths have been obtained. -/
def targetOffset : Extended → Program (Option Nat)
  | .inf true => .raise .rangeError
  | .inf false => .done none
  | .finite z => if z < 0 then .raise .rangeError else .done (some z.toNat)

def checkExtent (offset : Option Nat) (targetLength sourceLength : Nat) : Program Nat := do
  let some n := offset | .raise .rangeError
  if sourceLength + n > targetLength then return ← .raise .rangeError
  return n

def setFromArrayLike (r : Realm) (obj : ObjectId) (offset : Option Nat) (source : Value) :
    Program Unit := do
  let dst ← validateTypedArrayBounds obj .sc
  let src ← toObject r source
  let len ← lengthOfArrayLike r src
  let start ← checkExtent offset dst.length len
  for k in [:len] do
    let v ← get src (← indexKey k)
    setElement r obj (start+k) v

def setFromTypedArray (r : Realm) (obj : ObjectId) (offset : Option Nat) (source : ObjectId) :
    Program Unit := do
  let dst ← validateTypedArrayBounds obj .sc
  let src ← validateTypedArrayBounds source .sc
  let start ← checkExtent offset dst.length src.length
  let srcType := src.view.element
  let dstType := dst.view.element
  if srcType.big != dstType.big then return ← .raise .typeError
  let srcSlots ← bufferSlots src.view.buffer
  let dstSlots ← bufferSlots dst.view.buffer
  let (sourceBuffer,first) ←
    if src.view.buffer == dst.view.buffer || sameSharedBlock srcSlots dstSlots then do
      let copy ← cloneArrayBuffer r src.view.buffer src.view.byteOffset src.byteLength
      pure (copy,0)
    else pure (src.view.buffer,src.view.byteOffset)
  let dest := typedPosition dst.view start
  if srcType == dstType then
    copyBytes sourceBuffer dst.view.buffer first dest (src.length * dstType.size) false
  else
    for k in [:src.length] do
      let x ← getValueFromBuffer sourceBuffer (first + k*srcType.size) srcType true .unordered
      setValueInBuffer dst.view.buffer (dest + k*dstType.size) dstType x true .unordered

def set (r : Realm) (recv source offset : Value) : Program Value := do
  let obj ← requireObject recv
  let _ ← typedArraySlots obj
  let start ← targetOffset (← interpret (toIntegerOrInfinity r.options offset))
  if let .object src := source then
    if (← read src).typedArray.isSome then
      setFromTypedArray r obj start src
      return .undefined
  setFromArrayLike r obj start source
  return .undefined

def prepareSort (r : Realm) (mode : Sort.Mode) (recv comparator : Value) :
    Program Sort.Prepared := do
  if comparator ≠ .undefined then ArrayFn.checkCallback comparator
  let w ← validateTypedArray recv .sc
  let destination ← if mode == .copy then typedArrayCreateSameType r w.obj w.length else pure w.obj
  return ⟨w.obj,w.length,destination⟩

/-- Like Array.prototype.sort, typed sorting needs a constraint over all
potential comparisons in addition to the actual sequence of calls. -/
inductive SortEvaluation (δ : Dispatch) (policy : Sort.Policy) (r : Realm) (mode : Sort.Mode)
    (recv comparator : Value) : Heap → Heap → Outcome Value → Prop where
  | prepareError (error : Runs δ h (prepareSort r mode recv comparator) h' (.error err)) :
      SortEvaluation δ policy r mode recv comparator h h' (.error err)
  | sortError (beginSort : Runs δ h (prepareSort r mode recv comparator) h₁ (.ok state))
      (error : Sort.SortIndexedProperties δ policy state.obj state.length (compareObserved r comparator)
        .readThrough false h₁ h₂ (.error err)) :
      SortEvaluation δ policy r mode recv comparator h h₂ (.error err)
  | write (beginSort : Runs δ h (prepareSort r mode recv comparator) h₁ (.ok state))
      (sort : Sort.SortIndexedProperties δ policy state.obj state.length (compareObserved r comparator)
        .readThrough false h₁ h₂ (.ok items))
      (finish : Runs δ h₂ (writeList r state.destination items) h₃ result) :
      SortEvaluation δ policy r mode recv comparator h h₃ result

def sort (δ : Dispatch) (policy : Sort.Policy) (r : Realm) := SortEvaluation δ policy r .inPlace
def toSorted (δ : Dispatch) (policy : Sort.Policy) (r : Realm) := SortEvaluation δ policy r .copy

end TypedFn

def typedMethod (r : Realm) (m : TypedMethod) (recv : Value) (args : List Value) :
    Program Value :=
  let a := argument args 0
  let b := argument args 1
  let c := argument args 2
  match m with
  | .fromSource => TypedFn.fromSource r recv a b c
  | .ofItems => TypedFn.ofItems r recv args
  | .buffer => TypedFn.buffer recv
  | .byteLength => TypedFn.measure recv TypedWitness.byteLength
  | .byteOffset => TypedFn.measure recv (fun w => w.view.byteOffset)
  | .length => TypedFn.measure recv TypedWitness.length
  | .tag => TypedFn.tag recv
  | .getAt => TypedFn.getAt r recv a
  | .copyWithin => TypedFn.copyWithin r recv a b c
  | .entries => TypedFn.iter r recv .pair
  | .every => TypedFn.quantify r true recv a b
  | .fill => TypedFn.fill r recv a b c
  | .filter => TypedFn.filter r recv a b
  | .find => TypedFn.find r false false recv a b
  | .findIndex => TypedFn.find r false true recv a b
  | .findLast => TypedFn.find r true false recv a b
  | .findLastIndex => TypedFn.find r true true recv a b
  | .forEach => TypedFn.forEach recv a b
  | .includes => TypedFn.includes r recv a b
  | .indexOf => TypedFn.indexOf r recv a b
  | .join => TypedFn.join r recv a
  | .keys => TypedFn.iter r recv .key
  | .lastIndexOf => TypedFn.lastIndexOf r recv a args[1]?
  | .map => TypedFn.map r recv a b
  | .reduce => TypedFn.reduce false recv a args[1]?
  | .reduceRight => TypedFn.reduce true recv a args[1]?
  | .reverse => TypedFn.reverse r recv
  | .set => TypedFn.set r recv a b
  | .slice => TypedFn.slice r recv a b
  | .some => TypedFn.quantify r false recv a b
  | .subarray => TypedFn.subarray r recv a b
  | .toLocaleString => TypedFn.toLocaleString r recv
  | .toReversed => TypedFn.toReversed r recv
  | .values => TypedFn.iter r recv .value
  | .replaceAt => TypedFn.replaceAt r recv a b

def typedStaticMethods : List (JSString × Nat × TypedMethod) := [
  (lit "from",1,.fromSource), (lit "of",0,.ofItems)]

def typedGetters : List (JSString × TypedMethod) := [
  (lit "buffer",.buffer), (lit "byteLength",.byteLength), (lit "byteOffset",.byteOffset),
  (lit "length",.length)]

def typedMethods : List (JSString × Nat × TypedMethod) := [
  (lit "at",1,.getAt), (lit "copyWithin",2,.copyWithin), (lit "entries",0,.entries),
  (lit "every",1,.every), (lit "fill",1,.fill), (lit "filter",1,.filter),
  (lit "find",1,.find), (lit "findIndex",1,.findIndex), (lit "findLast",1,.findLast),
  (lit "findLastIndex",1,.findLastIndex), (lit "forEach",1,.forEach),
  (lit "includes",1,.includes), (lit "indexOf",1,.indexOf), (lit "join",1,.join),
  (lit "keys",0,.keys), (lit "lastIndexOf",1,.lastIndexOf), (lit "map",1,.map),
  (lit "reduce",1,.reduce), (lit "reduceRight",1,.reduceRight), (lit "reverse",0,.reverse),
  (lit "set",1,.set), (lit "slice",2,.slice), (lit "some",1,.some),
  (lit "subarray",2,.subarray), (lit "toLocaleString",0,.toLocaleString),
  (lit "toReversed",0,.toReversed), (lit "values",0,.values), (lit "with",2,.replaceAt)]

end Ecma262.Runtime
