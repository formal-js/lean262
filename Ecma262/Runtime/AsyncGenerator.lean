module

public import Ecma262.Runtime.GeneratorYield

@[expose] public section

namespace Ecma262.Runtime

/-- The context, state and queue are represented by one async generator
slot record. A suspended frame is consumed while the body is executing,
so validation must not require a currently suspended frame. -/
def asyncGeneratorValidate (recv : Value) (brand : Option JSString) : Program Unit := do
  let .object g := recv | .raise .typeError
  let some slots := (← read g).generatorSlots | .raise .typeError
  unless slots.asynchronous && slots.brand == brand do .raise .typeError

def asyncGeneratorEnqueue (g : ObjectId) (method : GeneratorMethod) (v : Value)
    (cap : PromiseCapability) : Program Unit :=
  updateGenerator g fun slots => {slots with queue := slots.queue ++ [⟨method,v,cap⟩]}

namespace AsyncGenerator

/-- AwaitReturn tail-calls DrainQueue on a synchronous PromiseResolve
failure, and DrainQueue tail-calls AwaitReturn on reaching a return. -/
inductive Phase where
  | drain
  | awaitReturn

def awaitReturnStep (r : Realm) (g : ObjectId) (value : Value) : Program (Phase ⊕ Unit) := do
  match ← (promiseResolve r r.promiseConstructor value).capture with
  | .error e =>
    asyncGeneratorCompleteStep r g (.error (← thrownValue r e)) true
    return .inl .drain
  | .ok promise =>
    let yes ← createBuiltinFunction r (.generatorAwaitReturn g false) 1 (.str JSString.empty)
    let no ← createBuiltinFunction r (.generatorAwaitReturn g true) 1 (.str JSString.empty)
    let _ ← performPromiseThen r promise (.object yes) (.object no)
    return .inr ()

/-- Re-read the queue after each completion. Resolving with an iterator
result can trigger a thenable getter that enqueues more requests. An
awaited return stays at the head until its reaction runs. -/
def queueStep (r : Realm) (g : ObjectId) (phase : Phase) : Program (Phase ⊕ Unit) := do
  let slots ← generatorSlots g
  unless slots.state == .drainingQueue do return ← required none
  match phase with
  | .awaitReturn =>
    let some ⟨.returnValue,v,_⟩ := slots.queue.head? | required none
    awaitReturnStep r g v
  | .drain =>
    let some req := slots.queue.head? | do
      setGeneratorState g .completed
      return .inr ()
    let result ← match req.method with
      | .next => pure (Except.ok Value.undefined)
      | .throwValue => pure (.error req.value)
      | .returnValue => return .inl .awaitReturn
    asyncGeneratorCompleteStep r g result true
    return .inl .drain

end AsyncGenerator

def asyncGeneratorDrainQueue (r : Realm) (g : ObjectId) : Program Unit :=
  Program.repeatFrom .drain (AsyncGenerator.queueStep r g)

def asyncGeneratorAwaitReturn (r : Realm) (g : ObjectId) : Program Unit :=
  Program.repeatFrom .awaitReturn (AsyncGenerator.queueStep r g)

def generatorAwaitReturnReaction (r : Realm) (g : ObjectId) (reject : Bool) (v : Value) :
    Program Value := do
  unless (← generatorSlots g).state == .drainingQueue do return ← required none
  asyncGeneratorCompleteStep r g (if reject then .error v else .ok v) true
  asyncGeneratorDrainQueue r g
  return .undefined

/-- The drive command has already restored the caller's context on
return. A yield handled its own request, while await leaves it pending.
Only final completion starts draining here. -/
def driveAsyncGenerator (r : Realm) (g : ObjectId) (input : Outcome Value) : Program Unit := do
  let .finish result ← Program.issue (.driveGenerator g input) | return ()
  setGeneratorState g .drainingQueue
  let outcome ← match result with
    | .normal _ => pure (Except.ok Value.undefined)
    | .returnValue v => pure (.ok v)
    | .throw reason => pure (.error reason)
    | .breakLoop .. | .continueLoop .. => required none
  asyncGeneratorCompleteStep r g outcome true
  asyncGeneratorDrainQueue r g

def asyncGeneratorResume (r : Realm) (g : ObjectId) (input : Outcome Value) : Program Unit := do
  let state := (← generatorSlots g).state
  unless state == .suspendedStart || state == .suspendedYield do return ← required none
  setGeneratorState g .executing
  driveAsyncGenerator r g input

/-- Await inside an async generator resumes an executing generator.
Ordinary async functions instead use the saved async block continuation. -/
def resumeReaction (r : Realm) (index : Nat) (reject : Bool) (v : Value) : Program Value := do
  let some g ← Program.issue (.claimGeneratorAwait index) | resumeAwait index reject v
  driveAsyncGenerator r g (if reject then .error (.thrown v) else .ok v)
  return .undefined

namespace AsyncGenerator

def next (r : Realm) (g : ObjectId) (v : Value) (cap : PromiseCapability) : Program Unit := do
  let state := (← generatorSlots g).state
  if state == .completed then
    return ← completeGeneratorRequest r cap (.ok .undefined) true none
  asyncGeneratorEnqueue g .next v cap
  if state == .suspendedStart || state == .suspendedYield then
    asyncGeneratorResume r g (.ok v)

def returnValue (r : Realm) (g : ObjectId) (v : Value) (cap : PromiseCapability) :
    Program Unit := do
  asyncGeneratorEnqueue g .returnValue v cap
  let state := (← generatorSlots g).state
  match state with
  | .suspendedStart | .completed =>
    if state == .suspendedStart then Program.issue (.discardGenerator g)
    setGeneratorState g .drainingQueue
    asyncGeneratorAwaitReturn r g
  | .suspendedYield => asyncGeneratorResume r g (.error (.returned v))
  | .executing | .drainingQueue => return ()

def throwValue (r : Realm) (g : ObjectId) (v : Value) (cap : PromiseCapability) :
    Program Unit := do
  let state := (← generatorSlots g).state
  if state == .suspendedStart then
    Program.issue (.discardGenerator g)
    setGeneratorState g .completed
  if state == .suspendedStart || state == .completed then
    return ← completeGeneratorRequest r cap (.error v) true none
  asyncGeneratorEnqueue g .throwValue v cap
  if state == .suspendedYield then asyncGeneratorResume r g (.error (.thrown v))

end AsyncGenerator

def asyncGeneratorMethod (r : Realm) (method : GeneratorMethod) (recv v : Value) :
    Program Value := do
  let cap ← newIntrinsicCapability r
  ifAbruptRejectPromise r cap (← (asyncGeneratorValidate recv none).capture) fun _ => do
    let .object g := recv | required none
    match method with
    | .next => AsyncGenerator.next r g v cap
    | .returnValue => AsyncGenerator.returnValue r g v cap
    | .throwValue => AsyncGenerator.throwValue r g v cap
    return .object cap.promise

end Ecma262.Runtime
