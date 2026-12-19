module

public import Ecma262.Runtime.FunctionCreate
public import Ecma262.Runtime.JobCallback

@[expose] public section

namespace Ecma262.Runtime

def newRecord (p : PromiseRecord) : Program RecordId := .issue (.newRecord p)
def readRecord (id : RecordId) : Program PromiseRecord := .issue (.readRecord id)
def writeRecord (id : RecordId) (p : PromiseRecord) : Program Unit := .issue (.writeRecord id p)

def createPromiseClosure (r : Realm) (op : PromiseClosure) (len : Nat) : Program ObjectId :=
  createBuiltinFunction r (.promiseClosure op) len (.str JSString.empty)

def ifAbruptRejectPromise (r : Realm) (cap : PromiseCapability) (result : Outcome α)
    (success : α → Program Value) : Program Value := do
  match result with
  | .ok x => success x
  | .error e =>
    let _ ← call (.object cap.reject) .undefined [← thrownValue r e]
    return .object cap.promise

def rejectionTracker (obj : ObjectId) (handled : Bool) : Program Unit :=
  .issue (.trackRejection obj handled)

def jobRealm (r : Realm) (cb : JobCallback) : Program Realm := do
  match ← (getFunctionRealm r cb.callback).capture with
  | .ok realm => return realm
  | .error _ => return r

def enqueueReaction (r : Realm) (reaction : PromiseReaction) (arg : Value) : Program Unit := do
  let realm ← match reaction.handler with
    | none => pure none
    | some fn => some <$> jobRealm r fn
  Program.issue (.enqueuePromise (.reaction reaction arg) realm)

def enqueueThenable (r : Realm) (promise thenable : ObjectId) (cb : JobCallback) : Program Unit := do
  let realm ← jobRealm r cb
  Program.issue (.enqueuePromise (.thenable promise thenable cb) (some realm))

end Ecma262.Runtime
