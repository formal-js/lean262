module

public import Ecma262.Runtime.PromiseCore

@[expose] public section

namespace Ecma262.Runtime

/-- Only genuine promises can be returned by identity. The observable
constructor lookup is performed before creating a capability. -/
def promiseResolve (r : Realm) (ctor : ObjectId) (x : Value) : Program ObjectId := do
  if ← isPromise x then
    let obj ← requireObject x
    if (← get obj (key "constructor")) = .object ctor then return obj
  let cap ← newPromiseCapability r (.object ctor)
  let _ ← call (.object cap.resolve) .undefined [x]
  return cap.promise

/-- The cleanup's successful resolution restores the original completion.
A rejected cleanup bypasses this fulfillment handler. -/
def promiseThunk (v : Value) (reject : Bool) : Program Value :=
  if reject then .fail (.thrown v) else .done v

def promiseFinally (r : Realm) (ctor fn : ObjectId) (reject : Bool) (v : Value) : Program Value := do
  let result ← call (.object fn) .undefined
  let p ← promiseResolve r ctor result
  let thunk ← createPromiseClosure r (.thunk v reject) 0
  invokeValue r (.object p) (key "then") [.object thunk]

namespace PromiseFn

def reject (r : Realm) (ctor reason : Value) : Program Value := do
  let cap ← newPromiseCapability r ctor
  let _ ← call (.object cap.reject) .undefined [reason]
  return .object cap.promise

def resolve (r : Realm) (ctor x : Value) : Program Value := do
  return .object (← promiseResolve r (← requireObject ctor) x)

/-- Call precedes capability creation. In the normal case PromiseResolve
can return the callback's own promise without constructing anything. -/
def tryCall (r : Realm) (recv callback : Value) (args : List Value) : Program Value := do
  let ctor ← requireObject recv
  match ← (call callback .undefined args).capture with
  | .error e => reject r recv (← thrownValue r e)
  | .ok v => return .object (← promiseResolve r ctor v)

def resolversObject (r : Realm) (cap : PromiseCapability) : Program Value := do
  let obj ← ordinaryObjectCreate (some r.objectProto)
  createDataPropertyOrThrow obj (key "promise") (.object cap.promise)
  createDataPropertyOrThrow obj (key "resolve") (.object cap.resolve)
  createDataPropertyOrThrow obj (key "reject") (.object cap.reject)
  return .object obj

def withResolvers (r : Realm) (recv : Value) : Program Value := do
  resolversObject r (← newPromiseCapability r recv)

def catchError (r : Realm) (recv onRejected : Value) : Program Value :=
  invokeValue r recv (key "then") [.undefined,onRejected]

def finallyDo (r : Realm) (recv onFinally : Value) : Program Value := do
  let obj ← requireObject recv
  let ctor ← speciesConstructor r obj r.promiseConstructor
  unless ← isCallable onFinally do
    return ← invokeValue r recv (key "then") [onFinally,onFinally]
  let fn ← requireObject onFinally
  let fulfilled ← createPromiseClosure r (.finallyDo ctor fn false) 1
  let rejected ← createPromiseClosure r (.finallyDo ctor fn true) 1
  invokeValue r recv (key "then") [.object fulfilled,.object rejected]

def thenDo (r : Realm) (recv fulfilled rejected : Value) : Program Value := do
  unless ← isPromise recv do return ← .raise .typeError
  let obj ← requireObject recv
  let ctor ← speciesConstructor r obj r.promiseConstructor
  let cap ← newPromiseCapability r (.object ctor)
  performPromiseThen r obj fulfilled rejected (some cap)

end PromiseFn

def promiseStaticMethods : List (JSString × Nat × PromiseMethod) := [
  (lit "reject",1,.reject), (lit "resolve",1,.resolve), (lit "try",1,.tryCall),
  (lit "withResolvers",0,.withResolvers)]

def promiseProtoMethods : List (JSString × Nat × PromiseMethod) := [
  (lit "catch",1,.catchError), (lit "finally",1,.finallyDo), (lit "then",2,.thenDo)]

def promiseMethod (r : Realm) (op : PromiseMethod) (recv : Value) (args : List Value) :
    Program Value :=
  let first := argument args 0
  match op with
  | .reject => PromiseFn.reject r recv first
  | .resolve => PromiseFn.resolve r recv first
  | .tryCall => PromiseFn.tryCall r recv first args.tail
  | .withResolvers => PromiseFn.withResolvers r recv
  | .catchError => PromiseFn.catchError r recv first
  | .finallyDo => PromiseFn.finallyDo r recv first
  | .thenDo => PromiseFn.thenDo r recv first (argument args 1)

end Ecma262.Runtime
