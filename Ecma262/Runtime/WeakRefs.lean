module

public import Ecma262.Runtime.WeakCollections
public import Ecma262.Runtime.JobCallback

@[expose] public section

namespace Ecma262.Runtime

def weakRefConstructor (r : Realm) (nt : Option ObjectId) (target : Value) :
    Program ObjectId := do
  let some ctor := nt | .raise .typeError
  unless ← canBeHeldWeakly target do return ← .raise .typeError
  let obj ← ordinaryCreateFromConstructor r ctor (fun realm => realm.weakProto .ref) ["WeakRefTarget"]
  Program.issue (.keepAlive target)
  write obj {(← read obj).initializeSlots ["WeakRefTarget"] with weakRefTarget := some (some target)}
  return obj

/-- WeakRefDeref on the contents of an already-validated [[WeakRefTarget]]. -/
def weakRefDeref : Option Value → Program Value
  | none => return .undefined
  | some v => Program.issue (.derefTarget v)

def weakRefPrototypeDeref (recv : Value) : Program Value := do
  let obj ← requireObject recv
  let some slot := (← read obj).weakRefTarget | .raise .typeError
  weakRefDeref slot

/-- The two remaining slots already exist when the callback is captured. -/
def registryBeforeCapture (r : Realm) (proto : ObjectId) : Cell :=
  {ordinaryWithSlots (some proto) ["CleanupCallback","Cells"] with realm := some r}

def registryAfterCapture (c : Cell) (callback : JobCallback) : Cell :=
  {c with
    undefinedSlots := c.undefinedSlots.filter (fun s => s != "CleanupCallback" && s != "Cells")
    finalization := some {callback}}

/-- The active constructor supplies [[Realm]], even when NewTarget supplies
a different prototype. Install that realm before the host captures the
callback at registration time. -/
def finalizationRegistryConstructor (r : Realm) (nt : Option ObjectId)
    (cleanupCallback : Value) : Program ObjectId := do
  let some ctor := nt | .raise .typeError
  unless ← isCallable cleanupCallback do return ← .raise .typeError
  let callback ← requireObject cleanupCallback
  let proto ← getPrototypeFromConstructor r ctor (fun realm => realm.weakProto .registry)
  let obj ← alloc (registryBeforeCapture r proto)
  let jobCallback ← hostMakeJobCallback r.browser callback
  write obj (registryAfterCapture (← read obj) jobCallback)
  return obj

def finalizationRegister (recv target held unregisterToken : Value) : Program Value := do
  let obj ← requireObject recv
  let c ← read obj
  let some slots := c.finalization | .raise .typeError
  unless ← canBeHeldWeakly target do return ← .raise .typeError
  if target.sameValue held then return ← .raise .typeError
  let token ← if ← canBeHeldWeakly unregisterToken then pure (some unregisterToken)
    else if unregisterToken = .undefined then pure none else Program.raise .typeError
  let cell : FinalizationCell := {target := some target, held, token}
  let updated := {slots with cells := slots.cells ++ [cell]}
  write obj {c with finalization := some updated}
  return .undefined

/-- Unregistration removes every cell with a matching token, including
cells whose target was already cleared but whose cleanup is still pending. -/
def withoutToken (cells : List FinalizationCell) (token : Value) : List FinalizationCell :=
  cells.filter fun cell => decide (cell.token ≠ some token)

def finalizationUnregister (recv token : Value) : Program Value := do
  let obj ← requireObject recv
  let c ← read obj
  let some slots := c.finalization | .raise .typeError
  unless ← canBeHeldWeakly token do return ← .raise .typeError
  let cells := withoutToken slots.cells token
  if cells.length = slots.cells.length then return .boolean false
  write obj {c with finalization := some {slots with cells}}
  return .boolean true

def weakConstructor (r : Realm) (kind : WeakKind) (nt : Option ObjectId)
    (args : List Value) : Program ObjectId :=
  let first := argument args 0
  match kind with
  | .map => weakMapConstructor r nt first
  | .set => weakSetConstructor r nt first
  | .ref => weakRefConstructor r nt first
  | .registry => finalizationRegistryConstructor r nt first

def weakMethod (_r : Realm) (op : WeakMethod) (recv : Value)
    (args : List Value) : Program Value :=
  match op with
  | .map m => weakMapMethod m recv args
  | .set m => weakSetMethod m recv args
  | .deref => weakRefPrototypeDeref recv
  | .register => finalizationRegister recv (argument args 0) (argument args 1) (argument args 2)
  | .unregister => finalizationUnregister recv (argument args 0)

end Ecma262.Runtime
