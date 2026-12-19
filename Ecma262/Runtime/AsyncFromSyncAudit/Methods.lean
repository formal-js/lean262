module

public import Ecma262.Runtime.AsyncFromSyncAudit.Continuation
public import Ecma262.Runtime.PromiseAudit.States.Control

@[expose] public section

namespace Ecma262.Runtime.AsyncFromSyncAudit
open ReferenceRecords ArgumentAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {δ : Dispatch} {r : Realm} {cap : PromiseCapability} {it : IteratorRecord}

/-- Both a throwing next and a non-object return set Done. The write
retains effects of the call on the adaptor's other properties. -/
def advance (δ : Dispatch) (r : Realm) (obj : ObjectId) (cap : PromiseCapability)
    (it : IteratorRecord) (arg : Option Value) : Effect Value :=
  inspect (nextObject δ it arg) fun
  | .ok result => continuation δ r result cap it true
  | .error err =>
    followed (objectSlot obj) fun current =>
    followed (writeSlot obj {current with syncIterator := some it.finish}) fun _ =>
    decline δ r cap err

theorem run_advance (obj : ObjectId) (arg : Option Value) :
    run δ (AsyncFn.nextWith r obj cap it arg) = advance δ r obj cap it arg := by
  simp only [AsyncFn.nextWith,advance,Bind.bind,run_bind,run_next,reply,followed_inspect]
  apply congrArg (inspect _)
  funext report
  cases report <;> simp only [record,run_bind,run_read,run_write,run_check,check,run_continuation]

def lookup (δ : Dispatch) (obj : ObjectId) (k : Key) : Effect (Option ObjectId) :=
  followed (method δ obj (.get k (.object obj))) fun
    | .undefined | .null => success none
    | .object fn => followed (objectSlot fn) fun cell =>
      if cell.callable then success (some fn) else ReferenceRecords.failure .typeError
    | _ => ReferenceRecords.failure .typeError

theorem run_lookup (obj : ObjectId) (k : Key) :
    run δ (getMethod r (.object obj) k) = lookup δ obj k := by
  simp only [getMethod,getV,lookup,Bind.bind,pure,Program.bind_assoc,run_bind,run_object,
    objectFor,followed_success,run_invoke]
  apply congrArg (followed _)
  funext fn
  cases fn <;> first | exact run_raise _ | exact run_done _ | skip
  simp only [run_bind,run_read,run_if,run_done,run_raise]

def relay (δ : Dispatch) (r : Realm) (cap : PromiseCapability) (it : IteratorRecord)
    (fn : ObjectId) (arg : Option Value) (flag : Bool) : Effect Value :=
  inspect (followed (dispatchCall δ (.object fn) (.object it.iterator) arg.toList) expectObject)
    fun out => check δ r cap out (fun result => continuation δ r result cap it flag)

theorem run_relay (fn : ObjectId) (arg : Option Value) (flag : Bool) :
    run δ (AsyncFn.forward r cap it fn arg flag) = relay δ r cap it fn arg flag := by
  simp only [AsyncFn.forward,relay,Bind.bind,run_inspect,run_call,run_check,run_continuation,
    inspect_followed]
  apply congrArg (inspect _)
  funext result
  cases result with
  | error => rfl
  | ok v => cases v <;> simp only [expectObject,inspect_success,inspect_failure,check]

def stop (δ : Dispatch) (r : Realm) (cap : PromiseCapability) (it : IteratorRecord)
    (arg : Option Value) : Effect Value :=
  inspect (lookup δ it.iterator (key "return")) fun method =>
  check δ r cap method fun
  | none => followed (run δ (createIterResultObject r (arg.getD .undefined) true)) fun obj =>
      deliver δ cap false (.object obj)
  | some fn => relay δ r cap it fn arg false

def interrupt (δ : Dispatch) (r : Realm) (cap : PromiseCapability) (it : IteratorRecord)
    (arg : Option Value) : Effect Value :=
  inspect (lookup δ it.iterator (key "throw")) fun method =>
  check δ r cap method fun
  | none => inspect (run δ (it.close r (.ok ()))) fun result =>
      check δ r cap result fun _ => decline δ r cap (.fault .typeError)
  | some fn => relay δ r cap it fn arg true

theorem run_stop (arg : Option Value) :
    run δ (AsyncFn.returnWith r cap it arg) = stop δ r cap it arg := by
  simp only [AsyncFn.returnWith,stop,Bind.bind,run_inspect,run_lookup,run_check]
  apply congrArg (inspect _)
  funext result
  apply congrArg (check _ _ _ _)
  funext m
  cases m <;> simp only [run_bind,run_settle,run_relay]

theorem run_interrupt (arg : Option Value) :
    run δ (AsyncFn.throwWith r cap it arg) = interrupt δ r cap it arg := by
  simp only [AsyncFn.throwWith,interrupt,Bind.bind,pure,run_inspect,run_lookup,run_check]
  apply congrArg (inspect _)
  funext result
  apply congrArg (check _ _ _ _)
  funext m
  cases m with
  | some => exact run_relay _ _ _
  | none => rw [run_inspect]; simp only [run_check,run_bind,run_call,run_done,decline];rfl

inductive Op where
  | next | stop | interrupt
  deriving DecidableEq

def Op.method : Op → AsyncIteratorMethod
  | .next => .next
  | .stop => .returnValue
  | .interrupt => .throwValue

def Op.name : Op → JSString
  | .next => lit "next"
  | .stop => lit "return"
  | .interrupt => lit "throw"

def Op.body (r : Realm) (obj : ObjectId) (cap : PromiseCapability) (it : IteratorRecord)
    (arg : Option Value) : Op → Program Value
  | .next => AsyncFn.nextWith r obj cap it arg
  | .stop => AsyncFn.returnWith r cap it arg
  | .interrupt => AsyncFn.throwWith r cap it arg

def Op.effect (δ : Dispatch) (r : Realm) (obj : ObjectId) (cap : PromiseCapability)
    (it : IteratorRecord) (arg : Option Value) : Op → Effect Value
  | .next => advance δ r obj cap it arg
  | .stop => AsyncFromSyncAudit.stop δ r cap it arg
  | .interrupt => AsyncFromSyncAudit.interrupt δ r cap it arg

theorem run_body (op : Op) (obj : ObjectId) (arg : Option Value) :
    run δ (op.body r obj cap it arg) = op.effect δ r obj cap it arg := by
  cases op
  · exact run_advance _ _
  · exact run_stop _
  · exact run_interrupt _

end Ecma262.Runtime.AsyncFromSyncAudit
