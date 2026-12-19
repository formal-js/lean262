module

public import Ecma262.Runtime.Resources
public import Ecma262.Runtime.FunctionCreate

@[expose] public section

namespace Ecma262.Runtime

def DisposableMethod.name (op : DisposableMethod) (asyncMode : Bool) : JSString :=
  match op with
  | .adopt => lit "adopt"
  | .«defer» => lit "defer"
  | .dispose => if asyncMode then lit "disposeAsync" else lit "dispose"
  | .disposed => lit "disposed"
  | .move => lit "move"
  | .use => lit "use"

def disposableName (asyncMode : Bool) : JSString :=
  if asyncMode then lit "AsyncDisposableStack" else lit "DisposableStack"

def Cell.withStack (c : Cell) (asyncMode : Bool) (slots : DisposableSlots) : Cell :=
  if asyncMode then {c with asyncDisposable := some slots}
  else {c with disposable := some slots}

def Cell.stackSlots (c : Cell) (asyncMode : Bool) : Option DisposableSlots :=
  if asyncMode then c.asyncDisposable else c.disposable

def disposableConstructor (r : Realm) (asyncMode : Bool) (nt : Option ObjectId) :
    Program ObjectId := do
  let some target := nt | .raise .typeError
  let slots := [if asyncMode then "AsyncDisposableState" else "DisposableState","DisposableResourceStack"]
  let obj ← ordinaryCreateFromConstructor r target (fun realm => realm.disposableProto asyncMode) slots
  write obj (((← read obj).initializeSlots slots).withStack asyncMode {})
  return obj

def disposeAdopt (fn : ObjectId) (value : Value) : Program Value :=
  call (.object fn) .undefined [value]

def wrapDisposeMethod (r : Realm) (fn : ObjectId) : Program ObjectId :=
  createBuiltinFunction r (.disposeSyncAdapter fn) 0 (.str JSString.empty)

def disposableKind (r : Realm) (asyncMode : Bool) : DisposeKind :=
  if asyncMode then .asyncDispose (wrapDisposeMethod r) else .sync

/-- AddDisposableResource receives a reference to the list before calling
GetDisposeMethod. Follow any transfers performed by a reentrant getter,
then append after any resources that getter registered. -/
def appendStackResource (obj : ObjectId) (asyncMode : Bool)
    (resource : DisposableResource) : Program Unit :=
  Program.repeatFrom obj fun owner => do
    let c ← read owner
    let slots ← required (c.stackSlots asyncMode)
    if let some next := slots.movedTo then return .inl next
    write owner (c.withStack asyncMode {slots with resources := slots.resources ++ [resource]})
    return .inr ()

def addStackResource (r : Realm) (asyncMode : Bool) (obj : ObjectId) (value : Value)
    (method : Option ObjectId := none) : Program Unit := do
  let some resource ← disposableResource r value (disposableKind r asyncMode) method | return ()
  appendStackResource obj asyncMode resource

def adoptResource (r : Realm) (asyncMode : Bool) (obj : ObjectId) (v onDispose : Value) :
    Program Value := do
  unless ← isCallable onDispose do return ← .raise .typeError
  let fn ← requireObject onDispose
  let closure ← createBuiltinFunction r (.disposeAdopt fn v) 0 (.str JSString.empty)
  addStackResource r asyncMode obj .undefined (some closure)
  return v

def deferResource (r : Realm) (asyncMode : Bool) (obj : ObjectId) (onDispose : Value) :
    Program Value := do
  unless ← isCallable onDispose do return ← .raise .typeError
  addStackResource r asyncMode obj .undefined (some (← requireObject onDispose))
  return .undefined

def useResource (r : Realm) (asyncMode : Bool) (obj : ObjectId) (value : Value) :
    Program Value := do
  addStackResource r asyncMode obj value
  return value

def movedStack (r : Realm) (asyncMode : Bool) (resources : List DisposableResource) : Cell :=
  let c : Cell := {base := Ordinary.create (some (r.disposableProto asyncMode))}
  c.withStack asyncMode {resources}

def moveStack (r : Realm) (asyncMode : Bool) (obj : ObjectId) (c : Cell)
    (slots : DisposableSlots) : Program Value := do
  let next ← alloc (movedStack r asyncMode slots.resources)
  write obj (c.withStack asyncMode {disposed := true,movedTo := some next})
  return .object next

/-- Mark disposed before the first callback. Even a throwing disposal
leaves the stack disposed. The stack's own list is not cleared. -/
def disposeStack (r : Realm) (asyncMode : Bool) (obj : ObjectId) (c : Cell)
    (slots : DisposableSlots) (waiter : Option AwaitOp) : Program Value := do
  if slots.disposed then return .undefined
  write obj (c.withStack asyncMode {slots with disposed := true})
  match ← disposeResources r slots.resources (.normal (some .undefined)) waiter with
  | .normal (some result) => return result
  | .throw e => .fail (.thrown e)
  | _ => required none

/-- The algorithm body for each method. The async Dispose operation runs
only inside the async built-in call protocol below. -/
def disposableMethod (r : Realm) (asyncMode : Bool) (op : DisposableMethod) (recv : Value)
    (args : List Value) (waiter : Option AwaitOp := none) : Program Value := do
  let obj ← requireObject recv
  let c ← read obj
  let some slots := c.stackSlots asyncMode | .raise .typeError
  let pending := fun work : Program Value =>
    if slots.disposed then Program.raise .referenceError else work
  match op with
  | .disposed => return .boolean slots.disposed
  | .dispose => disposeStack r asyncMode obj c slots waiter
  | .adopt => pending (adoptResource r asyncMode obj (argument args 0) (argument args 1))
  | .«defer» => pending (deferResource r asyncMode obj (argument args 0))
  | .move => pending (moveStack r asyncMode obj c slots)
  | .use => pending (useResource r asyncMode obj (argument args 0))

/-- The three fields needed from NewPromiseCapability(%Promise%). -/
abbrev DisposalCapability := PromiseCapability

abbrev NewDisposalCapability := Realm → Program DisposalCapability

def rejectAbrupt (r : Realm) (cap : DisposalCapability) (result : Outcome α)
    (success : α → Program Value) : Program Value := do
  match result with
  | .ok v => success v
  | .error err =>
    let _ ← call (.object cap.reject) .undefined [← thrownValue r err]
    return .object cap.promise

/-- The sync-disposal adapter intentionally discards the callback's
normal return value, including any Promise it might have returned. -/
def disposeSyncAdapter (r : Realm) (newCapability : NewDisposalCapability)
    (fn : ObjectId) (recv : Value) : Program Value := do
  let cap ← newCapability r
  let result ← (call (.object fn) recv).capture
  rejectAbrupt r cap result fun _ => do
    let _ ← call (.object cap.resolve) .undefined [.undefined]
    return .object cap.promise

structure AsyncDisposal where
  newCapability : NewDisposalCapability
  awaitOp : AwaitOp
  asyncFunctionStart : DisposalCapability → Statement → Program Unit

/-- The async branch of BuiltinCallOrConstruct for disposeAsync, inside
the callee context. AsyncFunctionStart receives a closure that performs
the brand check, state transition and awaited disposal. -/
def disposeAsyncCall (r : Realm) (ops : AsyncDisposal) (recv : Value) : Program Value := do
  let cap ← ops.newCapability r
  let body : Statement := completed r do
    let v ← disposableMethod r true .dispose recv [] (some ops.awaitOp)
    return .returnValue v
  ops.asyncFunctionStart cap body
  return .object cap.promise

end Ecma262.Runtime
