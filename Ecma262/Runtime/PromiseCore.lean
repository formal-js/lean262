module

public import Ecma262.Runtime.PromiseBase

@[expose] public section

namespace Ecma262.Runtime

/-- IsPromise tests the presence of [[PromiseState]]. A slot present
from allocation need not yet contain a state. -/
def Cell.hasPromiseState (c : Cell) : Bool :=
  c.promise.isSome || c.undefinedSlots.contains "PromiseState"

theorem Cell.hasPromiseState_iff (c : Cell) :
    c.hasPromiseState = true ↔ (∃ slots, c.promise = some slots) ∨
      "PromiseState" ∈ c.undefinedSlots := by
  simp [hasPromiseState,Option.isSome_iff_exists]

def isPromise : Value → Program Bool
  | .object o => do return (← read o).hasPromiseState
  | _ => pure false

def triggerPromiseReactions (r : Realm) (reactions : List PromiseReaction) (arg : Value) :
    Program Unit :=
  match reactions with
  | [] => pure ()
  | reaction :: rest => do
    enqueueReaction r reaction arg
    triggerPromiseReactions r rest arg

/-- The settled states carry the result and no reaction lists. The pending
state assertion rules out a second settlement of the same promise. -/
def fulfillPromise (r : Realm) (obj : ObjectId) (value : Value) : Program Unit := do
  let c ← read obj
  let slots ← required c.promise
  let .pending reactions _ := slots.state | required none
  write obj {c with promise := some {slots with state := .fulfilled value}}
  triggerPromiseReactions r reactions value

def rejectPromise (r : Realm) (obj : ObjectId) (reason : Value) : Program Unit := do
  let c ← read obj
  let slots ← required c.promise
  let .pending _ reactions := slots.state | required none
  write obj {c with promise := some {slots with state := .rejected reason}}
  unless slots.handled do rejectionTracker obj false
  triggerPromiseReactions r reactions reason

/-- The two functions share exactly one record. Its empty state is distinct
from a settled promise, since resolving to a thenable can leave it pending. -/
def createResolvingFunctions (r : Realm) (o : ObjectId) : Program (ObjectId × ObjectId) := do
  let record ← newRecord (.once (some o))
  let resolve ← createPromiseClosure r (.resolve record false) 1
  let reject ← createPromiseClosure r (.resolve record true) 1
  return (resolve,reject)

def resolvePromiseValue (r : Realm) (obj : ObjectId) (resolution : Value) : Program Unit := do
  if resolution.sameValue (.object obj) then
    let err ← alloc (errorCell (r.errorProto (.native .typeError)))
    return ← rejectPromise r obj (.object err)
  let .object thenable := resolution | fulfillPromise r obj resolution
  match ← (get thenable (key "then")).capture with
  | .error e => rejectPromise r obj (← thrownValue r e)
  | .ok thenAction =>
    unless ← isCallable thenAction do return ← fulfillPromise r obj resolution
    let callback ← hostMakeJobCallback r.browser (← requireObject thenAction)
    enqueueThenable r obj thenable callback

/-- Clear the shared reference before any access to the resolution's
properties. A getter can call either function again synchronously. -/
def promiseResolvingFunction (r : Realm) (record : RecordId) (reject : Bool) (value : Value) :
    Program Value := do
  let .once slot ← readRecord record | required none
  let some obj := slot | return .undefined
  writeRecord record (.once none)
  if reject then rejectPromise r obj value else resolvePromiseValue r obj value
  return .undefined

def promiseConstructor (r : Realm) (nt : Option ObjectId) (executor : Value) :
    Program ObjectId := do
  let some ctor := nt | .raise .typeError
  unless ← isCallable executor do return ← .raise .typeError
  let proto ← getPrototypeFromConstructor r ctor Realm.promiseProto
  let promise ← alloc {base := Ordinary.create (some proto), promise := some {}}
  let (resolve,reject) ← createResolvingFunctions r promise
  let result ← (call executor .undefined [.object resolve,.object reject]).capture
  if let .error e := result then
    let _ ← call (.object reject) .undefined [← thrownValue r e]
  return promise

/-- The guards are on the two stored values, not a separate called flag.
Supplying undefined twice leaves the executor callable a second time. -/
def promiseCapabilityExecutor (record : RecordId) (resolve reject : Value) : Program Value := do
  let .executor oldResolve oldReject ← readRecord record | required none
  if oldResolve ≠ .undefined then return ← .raise .typeError
  if oldReject ≠ .undefined then return ← .raise .typeError
  writeRecord record (.executor resolve reject)
  return .undefined

def newPromiseCapability (r : Realm) (ctor : Value) : Program PromiseCapability := do
  unless ← isConstructor ctor do return ← .raise .typeError
  let constructor ← requireObject ctor
  let record ← newRecord (.executor .undefined .undefined)
  let executor ← createPromiseClosure r (.executor record) 2
  let promise ← construct constructor [.object executor]
  let .executor resolve reject ← readRecord record | required none
  unless ← isCallable resolve do return ← .raise .typeError
  unless ← isCallable reject do return ← .raise .typeError
  return ⟨promise,← requireObject resolve,← requireObject reject⟩

def promiseHandler (browser : Bool) (v : Value) : Program (Option JobCallback) := do
  unless ← isCallable v do return none
  return some (← hostMakeJobCallback browser (← requireObject v))

def performPromiseThen (r : Realm) (obj : ObjectId) (fulfilled rejected : Value)
    (cap : Option PromiseCapability := none) : Program Value := do
  let onFulfilled ← promiseHandler r.browser fulfilled
  let onRejected ← promiseHandler r.browser rejected
  let fulfillReaction : PromiseReaction := ⟨cap,false,onFulfilled⟩
  let rejectReaction : PromiseReaction := ⟨cap,true,onRejected⟩
  let c ← read obj
  let slots ← required c.promise
  let state ← match slots.state with
    | .pending fs rs => pure (PromiseState.pending (fs ++ [fulfillReaction]) (rs ++ [rejectReaction]))
    | .fulfilled value => do
      enqueueReaction r fulfillReaction value
      pure slots.state
    | .rejected reason => do
      unless slots.handled do rejectionTracker obj true
      enqueueReaction r rejectReaction reason
      pure slots.state
  write obj {c with promise := some {state, handled := true}}
  match cap with
  | none => return .undefined
  | some result => return .object result.promise

end Ecma262.Runtime
