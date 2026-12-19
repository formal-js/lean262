module

public import Ecma262.Runtime.Async
public import Ecma262.Runtime.Array

@[expose] public section

namespace Ecma262.Runtime

def asyncBuiltin (r : Realm) (task : Program Value) : Program Value := do
  let cap ← newIntrinsicCapability r
  asyncFunctionStart cap (completed r do return .returnValue (← task))
  return .object cap.promise

def asyncMapper (r : Realm) (mapper recv v : Value) (index : Nat) : Program Value := do
  if mapper = .undefined then return v
  await r (← call mapper recv [v,.number (Number.ofInt index)])

def fromAsyncIterator (r : Realm) (obj : ObjectId) (it : IteratorRecord)
    (mapper recv : Value) : Program Value :=
  Program.repeatFrom 0 fun k => do
    if k ≥ 2^53 - 1 then
      let err ← thrownValue r (.fault .typeError)
      return ← asyncIteratorClose it r (.error (.thrown err)) (await r)
    let prop ← indexKey k
    let pending ← call it.nextMethod (.object it.iterator)
    let result ← requireObject (← await r pending)
    if ← iteratorComplete r result then
      set obj lengthKey (.number (Number.ofInt k)) true
      return .inr (.object obj)
    let next ← iteratorValue result
    ifAbruptCloseAsyncIterator it r (exposeThrow r do
      let mapped ← asyncMapper r mapper recv next k
      createDataPropertyOrThrow obj prop mapped) (await r)
    return .inl (k+1)

def fromAsyncSource (r : Realm) (items : Value) : Program (Option IteratorRecord) := do
  if let some f ← getMethod r items (.sym r.asyncIteratorSymbol) then
    return some (← getIteratorFromMethod items f)
  if let some f ← getMethod r items (.sym r.iteratorSymbol) then
    return some (← createAsyncFromSyncIterator r (← getIteratorFromMethod items f))
  return none

def arrayFromAsync (r : Realm) (ctor items mapper recv : Value) : Program Value := do
  if mapper ≠ .undefined then
    unless ← isCallable mapper do return ← .raise .typeError
  if let some it ← fromAsyncSource r items then
    return ← fromAsyncIterator r (← arrayFromTarget r ctor none) it mapper recv
  let source ← toObject r items
  let length ← lengthOfArrayLike r source
  let obj ← arrayFromTarget r ctor (some length)
  for k in [:length] do
    let prop ← indexKey k
    let v ← await r (← get source prop)
    let mapped ← asyncMapper r mapper recv v k
    createDataPropertyOrThrow obj prop mapped
  set obj lengthKey (.number (Number.ofInt length)) true
  return .object obj

end Ecma262.Runtime
