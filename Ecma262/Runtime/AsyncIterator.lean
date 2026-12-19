module

public import Ecma262.Runtime.PromiseMethods
public import Ecma262.Runtime.ForIn

@[expose] public section

namespace Ecma262.Runtime

def createAsyncFromSyncIterator (r : Realm) (it : IteratorRecord) : Program IteratorRecord := do
  let obj ← alloc {base := Ordinary.create (some r.asyncFromSyncIteratorProto), syncIterator := some it}
  getIteratorDirect obj

/-- Supply both concrete fallback and the caller's Await to for-await-of. -/
def asyncIteration (r : Realm) (awaitOp : AwaitOp) : AsyncIteration :=
  ⟨awaitOp,createAsyncFromSyncIterator r⟩

/-- GetIterator itself performs no Await. -/
def getIteratorByKind (r : Realm) (source : Value) (asyncMode : Bool) : Program IteratorRecord := do
  unless asyncMode do return ← getSyncIterator r source
  match ← getMethod r source (.sym r.asyncIteratorSymbol) with
  | some method => getIteratorFromMethod source method
  | none => createAsyncFromSyncIterator r (← getSyncIterator r source)

def asyncUnwrap (r : Realm) (done : Bool) (value : Value) : Program Value := do
  return .object (← createIterResultObject r value done)

def asyncCloseIterator (r : Realm) (it : IteratorRecord) (reason : Value) : Program Value :=
  it.close r (.error (.thrown reason))

namespace AsyncFn

def identity (recv : Value) : Program Value := .done recv

def settle (cap : PromiseCapability) (value : Value) : Program Value := do
  let _ ← call (.object cap.resolve) .undefined [value]
  return .object cap.promise

def attach (r : Realm) (cap : PromiseCapability) (wrapper : ObjectId)
    (fulfilled : ObjectId) (rejected : Value) : Program Value := do
  let _ ← performPromiseThen r wrapper (.object fulfilled) rejected (some cap)
  return .object cap.promise

/-- This built-in uses a promise capability directly. A successful return
is assimilated and its eventual value discarded, even for a primitive. -/
def disposeWith (r : Realm) (recv : Value) (cap : PromiseCapability) : Program Value := do
  let method ← (getMethod r recv (key "return")).capture
  ifAbruptRejectPromise r cap method fun
    | none => settle cap .undefined
    | some f => do
      let result ← (call (.object f) recv).capture
      ifAbruptRejectPromise r cap result fun value => do
        let wrapped ← (promiseResolve r r.promiseConstructor value).capture
        ifAbruptRejectPromise r cap wrapped fun wrapper => do
          let unwrap ← createPromiseClosure r (.thunk .undefined false) 1
          attach r cap wrapper unwrap .undefined

def dispose (r : Realm) (recv : Value) : Program Value := do
  disposeWith r recv (← newPromiseCapability r (.object r.promiseConstructor))

/-- The same condition controls both an abrupt PromiseResolve and an
eventual rejection of the promise it returns. Failures getting done or
value are handled separately and never trigger this close. -/
def closeOnError (r : Realm) (it : IteratorRecord) (shouldClose : Bool)
    (p : Program α) : Program α :=
  if shouldClose then it.onAbrupt r p else p

end AsyncFn

def asyncFromSyncIteratorContinuation (r : Realm) (result : ObjectId)
    (cap : PromiseCapability) (it : IteratorRecord) (closeOnRejection : Bool) : Program Value := do
  let complete ← (iteratorComplete r result).capture
  ifAbruptRejectPromise r cap complete fun done => do
    let item ← (iteratorValue result).capture
    ifAbruptRejectPromise r cap item fun value => do
      let shouldClose := !done && closeOnRejection
      let wrapped ← (AsyncFn.closeOnError r it shouldClose
        (promiseResolve r r.promiseConstructor value)).capture
      ifAbruptRejectPromise r cap wrapped fun wrapper => do
        let fulfilled ← createPromiseClosure r (.unwrap done) 1
        let rejected ← if shouldClose then do
            pure (Value.object (← createPromiseClosure r (.closeIterator it) 1))
          else pure .undefined
        AsyncFn.attach r cap wrapper fulfilled rejected

namespace AsyncFn

/-- The wrapper is an internal object. Its slot is a specification
assertion, not an observable brand test that could throw a TypeError. -/
def withSync (r : Realm) (recv : Value)
    (body : ObjectId → PromiseCapability → IteratorRecord → Program Value) : Program Value := do
  let .object obj := recv | required none
  let some _ := (← read obj).syncIterator | required none
  let cap ← newPromiseCapability r (.object r.promiseConstructor)
  let it ← required (← read obj).syncIterator
  body obj cap it

def nextWith (r : Realm) (obj : ObjectId) (cap : PromiseCapability) (it : IteratorRecord)
    (arg : Option Value) : Program Value := do
  let (updated,reply) ← it.next arg
  if let .error _ := reply then
    write obj {← read obj with syncIterator := some updated}
  ifAbruptRejectPromise r cap reply fun result =>
    asyncFromSyncIteratorContinuation r result cap it true

def next (r : Realm) (recv : Value) (arg : Option Value) : Program Value :=
  withSync r recv fun obj cap it => nextWith r obj cap it arg

def forward (r : Realm) (cap : PromiseCapability) (it : IteratorRecord) (method : ObjectId)
    (arg : Option Value) (closeOnRejection : Bool) : Program Value := do
  let reply ← (call (.object method) (.object it.iterator) arg.toList).capture
  ifAbruptRejectPromise r cap reply fun value =>
    ifAbruptRejectPromise r cap (match value with
      | .object result => .ok result
      | _ => .error (.fault .typeError)) fun result =>
        asyncFromSyncIteratorContinuation r result cap it closeOnRejection

def returnWith (r : Realm) (cap : PromiseCapability) (it : IteratorRecord)
    (arg : Option Value) : Program Value := do
  let method ← (getMethod r (.object it.iterator) (key "return")).capture
  ifAbruptRejectPromise r cap method fun
    | none => do
      let result ← createIterResultObject r (arg.getD .undefined) true
      settle cap (.object result)
    | some f => forward r cap it f arg false

def returnValue (r : Realm) (recv : Value) (arg : Option Value) : Program Value :=
  withSync r recv fun _ cap it => returnWith r cap it arg

/-- If throw is missing, a failed IteratorClose wins. Otherwise reject
for the missing method, regardless of the argument that was supplied. -/
def throwWith (r : Realm) (cap : PromiseCapability) (it : IteratorRecord)
    (arg : Option Value) : Program Value := do
  let method ← (getMethod r (.object it.iterator) (key "throw")).capture
  ifAbruptRejectPromise r cap method fun
    | none => do
      let result ← (it.close r (.ok ())).capture
      ifAbruptRejectPromise r cap result fun _ => do
        let reason ← thrownValue r (.fault .typeError)
        let _ ← call (.object cap.reject) .undefined [reason]
        return .object cap.promise
    | some f => forward r cap it f arg true

def throwValue (r : Realm) (recv : Value) (arg : Option Value) : Program Value :=
  withSync r recv fun _ cap it => throwWith r cap it arg

end AsyncFn

def asyncIterator (r : Realm) (op : AsyncIteratorMethod) (recv : Value) (args : List Value) :
    Program Value :=
  match op with
  | .identity => AsyncFn.identity recv
  | .dispose => AsyncFn.dispose r recv
  | .next => AsyncFn.next r recv args.head?
  | .returnValue => AsyncFn.returnValue r recv args.head?
  | .throwValue => AsyncFn.throwValue r recv args.head?

end Ecma262.Runtime
