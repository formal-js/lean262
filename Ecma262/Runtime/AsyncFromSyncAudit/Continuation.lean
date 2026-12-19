module

public import Ecma262.Runtime.PromiseAudit.Resolution
public import Ecma262.Runtime.PromiseAudit.Dispatch
public import Ecma262.Runtime.ReferenceRecords.Private

@[expose] public section

namespace Ecma262.Runtime.AsyncFromSyncAudit
open ReferenceRecords ArgumentAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {δ : Dispatch} {r : Realm} {cap : PromiseCapability} {it : IteratorRecord}

/-- A resolver is called for its effects. It receives one argument,
and its own normal return value is discarded. -/
def deliver (δ : Dispatch) (cap : PromiseCapability) (reject : Bool) (v : Value) : Effect Value :=
  followed (dispatchCall δ (.object (if reject then cap.reject else cap.resolve)) .undefined [v])
    fun _ => success (.object cap.promise)

def decline (δ : Dispatch) (r : Realm) (cap : PromiseCapability) (e : Abrupt) : Effect Value :=
  followed (run δ (thrownValue r e)) (deliver δ cap true)

def check (δ : Dispatch) (r : Realm) (cap : PromiseCapability) (out : Outcome α)
    (k : α → Effect Value) : Effect Value :=
  match out with
  | .ok x => k x
  | .error e => decline δ r cap e

theorem run_check (out : Outcome α) (k : α → Program Value) :
    run δ (ifAbruptRejectPromise r cap out k) =
      check δ r cap out (fun x => run δ (k x)) := by
  cases out with
  | ok => rfl
  | error =>
    simp only [ifAbruptRejectPromise,Bind.bind,pure,run_bind,run_call,run_done,check,decline]
    rfl

theorem run_settle (v : Value) :
    run δ (AsyncFn.settle cap v) = deliver δ cap false v := by
  simp only [AsyncFn.settle,Bind.bind,pure,run_bind,run_call,run_done,deliver]
  rfl

/-- An internal fault must become an object before calling a potentially
effectful return method. A user-thrown value already has identity. -/
def close (δ : Dispatch) (r : Realm) (it : IteratorRecord) : Abrupt → Effect α
  | .fault e => followed (allocate (errorCell (r.errorProto (.native e)))) fun obj =>
      run δ (it.close r (.error (.thrown (.object obj))))
  | e => run δ (it.close r (.error e))

def protect (δ : Dispatch) (r : Realm) (it : IteratorRecord) (guard : Bool)
    (p : Effect α) : Effect α :=
  if guard then inspect p fun
    | .ok x => success x
    | .error e => close δ r it e
  else p

theorem run_protect (guard : Bool) (p : Program α) :
    run δ (AsyncFn.closeOnError r it guard p) = protect δ r it guard (run δ p) := by
  cases guard
  · rfl
  simp only [AsyncFn.closeOnError,protect,ite_true,IteratorRecord.onAbrupt,Bind.bind,run_inspect]
  apply congrArg (inspect _)
  funext out
  cases out with
  | ok => exact run_done _
  | error err =>
    cases err <;> first | rfl | simp only [closeWithError,close,Bind.bind,run_bind,run_alloc];rfl

def register (δ : Dispatch) (r : Realm) (cap : PromiseCapability) (obj yes : ObjectId)
    (no : Value) : Effect Value :=
  followed (run δ (performPromiseThen r obj (.object yes) no (some cap)))
    fun _ => success (.object cap.promise)

def handlers (δ : Dispatch) (r : Realm) (cap : PromiseCapability) (it : IteratorRecord)
    (done guard : Bool) (obj : ObjectId) : Effect Value :=
  followed (run δ (createPromiseClosure r (.unwrap done) 1)) fun yes =>
    if guard then
      followed (run δ (createPromiseClosure r (.closeIterator it) 1)) fun no =>
      register δ r cap obj yes (.object no)
    else register δ r cap obj yes .undefined

/-- Both properties are read even for true done. Only the PromiseResolve
operation is protected by IteratorClose. Its eventual rejection has the
same condition, implemented by the presence of a rejection callback. -/
def continuation (δ : Dispatch) (r : Realm) (obj : ObjectId) (cap : PromiseCapability)
    (it : IteratorRecord) (closeOnRejection : Bool) : Effect Value :=
  inspect (ArgumentAudit.completed δ r obj) fun first =>
  check δ r cap first fun done =>
  inspect (method δ obj (.get (key "value") (.object obj))) fun second =>
  check δ r cap second fun value =>
    let guard := !done && closeOnRejection
    inspect (protect δ r it guard (PromiseAudit.promise δ r r.promiseConstructor value)) fun result =>
    check δ r cap result (handlers δ r cap it done guard)

theorem run_attach (obj yes : ObjectId) (no : Value) :
    run δ (AsyncFn.attach r cap obj yes no) = register δ r cap obj yes no := by
  simp only [AsyncFn.attach,register,Bind.bind,pure,run_bind,run_done]

theorem run_continuation (obj : ObjectId) (flag : Bool) :
    run δ (asyncFromSyncIteratorContinuation r obj cap it flag) =
      continuation δ r obj cap it flag := by
  simp only [asyncFromSyncIteratorContinuation,continuation,Bind.bind,pure,
    run_inspect,ArgumentAudit.run_complete,run_check,iteratorValue,Runtime.get,run_invoke,
    run_protect,PromiseAudit.run_promise]
  simp only [run_bind]
  repeat' (first | apply congrArg (inspect _) | apply congrArg (check _ _ _ _)); funext x
  simp only [handlers]
  apply congrArg (followed _)
  funext yes
  split <;> simp only [run_bind,run_done,followed_success,run_attach]

end Ecma262.Runtime.AsyncFromSyncAudit
