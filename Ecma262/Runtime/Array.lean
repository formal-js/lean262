module

public import Ecma262.Runtime.TypedArray
public import Ecma262.Runtime.Keyed
public import Ecma262.Runtime.Errors

@[expose] public section

namespace Ecma262.Runtime

def arrayToString (r : Realm) (recv : Value) : Program Value := do
  let array ← toObject r recv
  let join ← get array (key "join")
  let fn := if ← isCallable join then join else .object r.objectToString
  call fn (.object array)

def arrayLengthArgument (n : Number) : Result Number :=
  let m := Number.ofInt n.toUint32
  if m.sameValueZero n then .ok m else .error .rangeError

def arrayConstructor (r : Realm) (active : ObjectId) (newTarget : Option ObjectId)
    (values : List Value) : Program ObjectId := do
  let proto ← getPrototypeFromConstructor r (newTarget.getD active) Realm.arrayProto
  match values with
  | [] => arrayCreate r 0 (some proto)
  | [v] =>
    let array ← arrayCreate r 0 (some proto)
    let n ← match v with
      | .number num => Program.fromResult (arrayLengthArgument num)
      | _ => do
        createDataPropertyOrThrow array (key "0") v
        pure (Number.ofInt 1)
    set array lengthKey (.number n) true
    return array
  | _ =>
    let array ← arrayCreate r values.length (some proto)
    for (v,k) in values.zipIdx do createDataPropertyOrThrow array (← indexKey k) v
    return array

def arrayFromTarget (r : Realm) (ctor : Value) (length : Option Nat) : Program ObjectId := do
  if ← isConstructor ctor then
    construct (← requireObject ctor) (length.toList.map fun (n : Nat) => .number (Number.ofInt n))
  else arrayCreate r (length.getD 0)

def arrayFromMap (mapper recv v : Value) (k : Nat) : Program Value :=
  if mapper = .undefined then pure v else call mapper recv [v,.number (Number.ofInt k)]

def arrayFromIterator (r : Realm) (array : ObjectId) (it : IteratorRecord)
    (mapper recv : Value) : Program Value :=
  Program.repeatFrom 0 fun k => do
    if k ≥ 2^53 - 1 then
      let err ← thrownValue r (.fault .typeError)
      return ← it.close r (.error (.thrown err))
    let prop ← indexKey k
    let some next ← it.takeValue r | do
      set array lengthKey (.number (Number.ofInt k)) true
      return .inr (.object array)
    it.onAbrupt r <| exposeThrow r do
      let mapped ← arrayFromMap mapper recv next k
      createDataPropertyOrThrow array prop mapped
    return .inl (k+1)

def arrayFrom (r : Realm) (ctor items mapper recv : Value) : Program Value := do
  unless mapper = .undefined do
    unless ← isCallable mapper do return ← .raise .typeError
  if let some method ← getMethod r items (.sym r.iteratorSymbol) then
    let array ← arrayFromTarget r ctor none
    let it ← getIteratorFromMethod items method
    return ← arrayFromIterator r array it mapper recv
  let source ← toObject r items
  let length ← lengthOfArrayLike r source
  let array ← arrayFromTarget r ctor (some length)
  for k in [:length] do
    let prop ← indexKey k
    let mapped ← arrayFromMap mapper recv (← get source prop) k
    createDataPropertyOrThrow array prop mapped
  set array lengthKey (.number (Number.ofInt length)) true
  return .object array

def arrayOf (r : Realm) (ctor : Value) (items : List Value) : Program Value := do
  let array ← arrayFromTarget r ctor (some items.length)
  for (v,k) in items.zipIdx do createDataPropertyOrThrow array (← indexKey k) v
  set array lengthKey (.number (Number.ofInt items.length)) true
  return .object array

def createArrayIterator (r : Realm) (array : ObjectId) (kind : Collections.IterKind) :
    Program ObjectId :=
  alloc {base := Ordinary.create (some r.arrayIteratorProto),
         arrayIterator := some {target := some array,kind}}

def arrayIter (r : Realm) (recv : Value) (kind : Collections.IterKind) : Program Value := do
  return .object (← createArrayIterator r (← toObject r recv) kind)

/-- Reading length can recursively advance or exhaust this same iterator.
Update only the slot specified by the algorithm on the then-current cell. -/
def updateArrayIterator (obj : ObjectId) (f : ArrayIterator → ArrayIterator) : Program Unit := do
  let c ← read obj
  let some it := c.arrayIterator | required none
  write obj {c with arrayIterator := some (f it)}

def arrayIteratorNext (r : Realm) (recv : Value) : Program Value := do
  let obj ← requireObject recv
  let some it := (← read obj).arrayIterator | .raise .typeError
  let some array := it.target | return .object (← createIterResultObject r .undefined true)
  let length ← if (← read array).typedArray.isSome then do
      pure (← validateTypedArrayBounds array .sc).length
    else lengthOfArrayLike r array
  if it.index ≥ length then
    updateArrayIterator obj (fun live => {live with target := none})
    return .object (← createIterResultObject r .undefined true)
  updateArrayIterator obj (fun live => {live with index := it.index + 1})
  let index := Value.number (Number.ofInt it.index)
  let result ← match it.kind with
    | .key => pure index
    | .value => get array (← indexKey it.index)
    | .pair => do
      let value ← get array (← indexKey it.index)
      pure (.object (← createArrayFromList r [index,value]))
  return .object (← createIterResultObject r result false)

set_option maxRecDepth 4096
set_option exponentiation.threshold 4096
theorem negative_zero_length : arrayLengthArgument .negZero = .ok Number.zero := by
  have h : Number.ofInt Number.negZero.toUint32 = Number.zero := by decide +kernel
  unfold arrayLengthArgument
  rw [h]
  rfl

theorem infinite_length (s : Bool) : arrayLengthArgument (.inf s) = .error .rangeError := by
  have h : Number.ofInt (Number.inf s).toUint32 = Number.zero := by cases s <;> decide +kernel
  unfold arrayLengthArgument
  rw [h]
  rfl
theorem no_mapping (v recv : Value) (k : Nat) :
    arrayFromMap .undefined recv v k = .done v := rfl

end Ecma262.Runtime
