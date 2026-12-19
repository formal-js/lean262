module

public import Ecma262.Runtime.PromiseCore

@[expose] public section

namespace Ecma262.Runtime

def getPromiseResolve (ctor : ObjectId) : Program ObjectId := do
  let fn ← get ctor (key "resolve")
  unless ← isCallable fn do return ← .raise .typeError
  requireObject fn

namespace PromiseCombinators

/-- The last decrement in PerformPromiseAny calls the rejection function
itself. Its abrupt result, if any, still passes through the outer algorithm. -/
def settle (r : Realm) (kind : Combinator) (cap : PromiseCapability)
    (items : List Value) : Program Value := do
  match kind with
  | .any =>
    let error ← alloc (errorCell (r.errorProto .aggregate))
    let errors ← createArrayFromList r items
    createNonEnumerableDataPropertyOrThrow error (key "errors") (.object errors)
    call (.object cap.reject) .undefined [.object error]
  | .all | .allSettled =>
    let values ← createArrayFromList r items
    call (.object cap.resolve) .undefined [.object values]
  | .race => required none

def snapshot (r : Realm) (reject : Bool) (v : Value) : Program Value := do
  let obj ← ordinaryObjectCreate (some r.objectProto)
  createDataPropertyOrThrow obj (key "status")
    (.string (if reject then lit "rejected" else lit "fulfilled"))
  createDataPropertyOrThrow obj (if reject then key "reason" else key "value") v
  return .object obj

/-- The results list and remaining count are always shared by exactly
the same closures. A missing index denotes the iterator's own decrement. -/
def decrement (r : Realm) (kind : Combinator) (cap : PromiseCapability)
    (results : RecordId) (entry : Option (Nat × Value)) : Program Value := do
  let .results items (n+1) ← readRecord results | required none
  let updated ← match entry with
    | none => pure items
    | some (index,v) =>
      if index < items.length then pure (items.set index v) else required none
  writeRecord results (.results updated n)
  if n = 0 then settle r kind cap updated else return .undefined

end PromiseCombinators

open PromiseCombinators

/-- For allSettled, the two functions for one index have the same
[[AlreadyCalled]] address. Each other index has its own address. -/
def promiseElement (r : Realm) (kind : Combinator) (cap : PromiseCapability)
    (results called : RecordId) (index : Nat) (reject : Bool) (v : Value) :
    Program Value := do
  let .called used ← readRecord called | required none
  if used then return .undefined
  writeRecord called (.called true)
  let item ← if kind = .allSettled then snapshot r reject v else pure v
  decrement r kind cap results (some (index,item))

namespace PromiseCombinators

def callbacks (r : Realm) (kind : Combinator) (cap : PromiseCapability)
    (results : RecordId) (index : Nat) : Program (ObjectId × ObjectId) := do
  let called ← newRecord (.called false)
  let make := fun reject =>
    createPromiseClosure r (.element kind cap results called index reject) 1
  match kind with
  | .all => return (← make false,cap.reject)
  | .any => return (cap.resolve,← make true)
  | .allSettled =>
    let fulfilled ← make false
    let rejected ← make true
    return (fulfilled,rejected)
  | .race => required none

/-- Call to the constructor's resolve may run a previously installed
callback synchronously. Re-read both shared fields after that call.
The increment precedes even the lookup of the next promise's "then". -/
def subscribe (r : Realm) (kind : Combinator) (ctor : ObjectId)
    (cap : PromiseCapability) (resolve : ObjectId) (results : RecordId)
    (index : Nat) (next : Value) : Program Nat := do
  let .results items count ← readRecord results | required none
  writeRecord results (.results (items ++ [.undefined]) count)
  let nextPromise ← call (.object resolve) (.object ctor) [next]
  let (fulfilled,rejected) ← callbacks r kind cap results index
  let nextIndex := index + 1
  let .results current remaining ← readRecord results | required none
  writeRecord results (.results current (remaining + 1))
  let _ ← invokeValue r nextPromise (key "then") [.object fulfilled,.object rejected]
  return nextIndex

/-- Preserve [[Done]] even across abrupt completions. IteratorStepValue
sets it on failure and exhaustion. A failed subscription leaves it clear.
Only the enclosing built-in, outside PerformPromise*, closes the iterator. -/
def loop (r : Realm) (it : IteratorRecord) (initial : σ)
    (visit : σ → Value → Program σ) (finish : Program Value) :
    Program (IteratorRecord.Reply Value) :=
  Program.repeatFrom (it,initial) fun (iterator,state) => do
    let (record,reply) ← iterator.stepValue r
    match reply with
    | .error e => return .inr (record,.error e)
    | .ok none => return .inr (record,← finish.capture)
    | .ok (some v) =>
      match ← (visit state v).capture with
      | .error e => return .inr (record,.error e)
      | .ok next => return .inl (record,next)

def collect (r : Realm) (kind : Combinator) (it : IteratorRecord) (ctor : ObjectId)
    (cap : PromiseCapability) (resolve : ObjectId) : Program (IteratorRecord.Reply Value) := do
  let results ← newRecord (.results [] 1)
  loop r it 0 (subscribe r kind ctor cap resolve results) do
    let _ ← decrement r kind cap results none
    return .object cap.promise

end PromiseCombinators

def performPromiseAll (r : Realm) (it : IteratorRecord) (ctor : ObjectId)
    (cap : PromiseCapability) (resolve : ObjectId) :=
  collect r .all it ctor cap resolve

def performPromiseAllSettled (r : Realm) (it : IteratorRecord) (ctor : ObjectId)
    (cap : PromiseCapability) (resolve : ObjectId) :=
  collect r .allSettled it ctor cap resolve

def performPromiseAny (r : Realm) (it : IteratorRecord) (ctor : ObjectId)
    (cap : PromiseCapability) (resolve : ObjectId) :=
  collect r .any it ctor cap resolve

def performPromiseRace (r : Realm) (it : IteratorRecord) (ctor : ObjectId)
    (cap : PromiseCapability) (resolve : ObjectId) : Program (IteratorRecord.Reply Value) :=
  loop r it () (fun _ next => do
    let nextPromise ← call (.object resolve) (.object ctor) [next]
    let _ ← invokeValue r nextPromise (key "then") [.object cap.resolve,.object cap.reject]
    return ()) (pure (.object cap.promise))

def finishPromiseCombination (r : Realm) (cap : PromiseCapability)
    (reply : IteratorRecord.Reply Value) : Program Value := do
  let (it,result) := reply
  match result with
  | .ok v => return v
  | .error e =>
    let pending ← if it.done then pure (.error e) else (withIteratorCompletion r result (it.close r)).capture
    ifAbruptRejectPromise r cap pending Program.done

def promiseCombine (r : Realm) (kind : Combinator) (recv iterable : Value) : Program Value := do
  let cap ← newPromiseCapability r recv
  let ctor ← requireObject recv
  ifAbruptRejectPromise r cap (← (getPromiseResolve ctor).capture) fun resolve => do
    ifAbruptRejectPromise r cap (← (getSyncIterator r iterable).capture) fun it => do
      let perform := match kind with
        | .all => performPromiseAll
        | .allSettled => performPromiseAllSettled
        | .any => performPromiseAny
        | .race => performPromiseRace
      finishPromiseCombination r cap (← perform r it ctor cap resolve)

end Ecma262.Runtime
