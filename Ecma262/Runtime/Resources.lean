module

public import Ecma262.Runtime.Errors
public import Ecma262.Runtime.Expression

@[expose] public section

namespace Ecma262.Runtime

abbrev Statement := Program Completion

def completed (r : Realm) (stmt : Statement) : Statement := do
  match ← stmt.capture with
  | .ok value => return value
  | .error (.returned v) => return .returnValue v
  | .error e => return .throw (← thrownValue r e)

def declarativePart : Environment → Option (Declarative × (Declarative → Environment))
  | .declarative d => some (d,.declarative)
  | .function f => some (f.toDeclarative, fun d => .function {f with toDeclarative := d})
  | .module m => some (m.toDeclarative, fun d => .module {m with toDeclarative := d})
  | .global g => some (g.declarative, fun d => .global {g with declarative := d})
  | .object _ => none

def resourcesOf (id : EnvId) : Program (List DisposableResource) := do
  let (d,_) ← required (declarativePart (← readEnv id))
  return d.resources

/-- The async case depends on the Promise adapter and Await. Synchronous
disposal needs neither operation. -/
inductive DisposeKind where
  | sync
  | asyncDispose (wrapSyncMethod : ObjectId → Program ObjectId)

def DisposeKind.isAsync : DisposeKind → Bool
  | .sync => false
  | .asyncDispose _ => true

def getDisposeMethod (r : Realm) (v : Value) (kind : DisposeKind) : Program (Option ObjectId) := do
  let _ ← requireObject v
  match kind with
  | .sync => getMethod r v (.sym r.disposeSymbol)
  | .asyncDispose wrap =>
    if let some f ← getMethod r v (.sym r.asyncDisposeSymbol) then return some f
    let some f ← getMethod r v (.sym r.disposeSymbol) | return none
    return some (← wrap f)

def disposableResource (r : Realm) (v : Value) (kind : DisposeKind)
    (method : Option ObjectId) : Program (Option DisposableResource) := do
  if let some fn := method then
    return some ⟨none,kind.isAsync,some fn,by simp⟩
  if v = .null ∨ v = .undefined then
    if kind.isAsync then return some ⟨none,true,none,by simp⟩
    return none
  let some fn ← getDisposeMethod r v kind | .raise .typeError
  return some ⟨some (← requireObject v),kind.isAsync,some fn,by simp⟩

def addDisposableResource (r : Realm) (env : EnvId) (v : Value) (kind : DisposeKind)
    (method : Option ObjectId := none) : Program Unit := do
  let some resource ← disposableResource r v kind method | return ()
  let (d,wrap) ← required (declarativePart (← readEnv env))
  writeEnv env (wrap {d with resources := d.resources ++ [resource]})

def disposalError (r : Realm) (pending : Completion) (error : Value) : Statement := do
  match pending with
  | .throw prior =>
    let obj ← alloc (errorCell (r.errorProto .suppressed))
    installSuppressed obj error prior
    return .throw (.object obj)
  | _ => return .throw error

abbrev AwaitOp := Value → Program Value

def awaitValue (op : Option AwaitOp) (v : Value) : Program Value :=
  match op with
  | some waitFor => waitFor v
  | none => required none

def disposeResources (r : Realm) (stack : List DisposableResource) (pending : Completion)
    (awaitOp : Option AwaitOp := none) : Statement := do
  let mut needsAwait := false
  let mut hasAwaited := false
  let mut out := pending
  for resource in stack.reverse do
    if !resource.asyncDispose && needsAwait && !hasAwaited then
      let _ ← awaitValue awaitOp .undefined
      needsAwait := false
    match resource.method with
    | none => needsAwait := true
    | some f =>
      let receiver := (resource.value.map Value.object).getD .undefined
      let mut answer ← (call (.object f) receiver).capture
      if let .ok value := answer then
        if resource.asyncDispose then
          answer ← (awaitValue awaitOp value).capture
          hasAwaited := true
      if let .error err := answer then
        out ← disposalError r out (← thrownValue r err)
  if needsAwait && !hasAwaited then
    let _ ← awaitValue awaitOp .undefined
  return out

theorem no_disposal (r : Realm) (pending : Completion) (waiter : Option AwaitOp) :
    disposeResources r [] pending waiter = Program.done pending := rfl

theorem sync_null_no_resource (r : Realm) :
    disposableResource r .null .sync none = .done none := rfl

end Ecma262.Runtime
