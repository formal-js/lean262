module

public import Ecma262.Runtime.ArgumentAudit.Completion

@[expose] public section

namespace Ecma262.Runtime.ArgumentAudit
open ReferenceRecords

def expectObject : Value → Effect ObjectId
  | .object o => success o
  | _ => ReferenceRecords.failure .typeError

def syncMethod (δ : Dispatch) (r : Realm) (source : Value) : Effect (Option ObjectId) :=
  followed (objectFor r source) fun o =>
  followed (method δ o (.get (.sym r.iteratorSymbol) source)) fun
    | .undefined | .null => success none
    | .object fn => followed (objectSlot fn) fun cell =>
      if cell.callable then success (some fn) else ReferenceRecords.failure .typeError
    | _ => ReferenceRecords.failure .typeError

def iteratorFrom (δ : Dispatch) (source : Value) (fn : ObjectId) : Effect IteratorRecord :=
  followed (dispatchCall δ (.object fn) source []) fun obj =>
  followed (expectObject obj) fun it =>
  followed (method δ it (.get (key "next") (.object it))) fun next =>
    success {iterator := it, nextMethod := next}

def sync (δ : Dispatch) (r : Realm) (source : Value) : Effect IteratorRecord :=
  followed (syncMethod δ r source) fun
    | none => ReferenceRecords.failure .typeError
    | some fn => iteratorFrom δ source fn

variable {δ : Dispatch} {r : Realm} {h final : Heap}

theorem run_object_required (v : Value) : run δ (requireObject v) = expectObject v := by
  cases v <;> first | exact run_raise _ | exact run_done _

theorem run_syncMethod (v : Value) :
    run δ (getMethod r v (.sym r.iteratorSymbol)) = syncMethod δ r v := by
  simp only [getMethod,getV,syncMethod,Bind.bind,pure,Program.bind_assoc,run_bind,run_object,run_invoke]
  congr 1
  funext o
  congr 1
  funext fn
  cases fn <;> first | exact run_raise _ | exact run_done _ | skip
  simp only [run_bind,run_read,run_if,run_done,run_raise]

theorem run_from (source : Value) (fn : ObjectId) :
    run δ (getIteratorFromMethod source fn) = iteratorFrom δ source fn := by
  simp only [getIteratorFromMethod,iteratorFrom,getIteratorDirect,Runtime.get,Bind.bind,pure,
    run_bind,run_call,run_object_required,run_invoke,run_done]

theorem run_sync (v : Value) : run δ (getSyncIterator r v) = sync δ r v := by
  simp only [getSyncIterator,sync,Bind.bind,run_bind,run_syncMethod]
  congr 1
  funext method
  cases method
  · exact run_raise _
  · exact run_from _ _

/-- Calling next and requiring an Object precede the check of done.
The value getter is reached only after a falsy done property. -/
def nextObject (δ : Dispatch) (it : IteratorRecord) (arg : Option Value) : Effect ObjectId :=
  followed (dispatchCall δ it.nextMethod (.object it.iterator) arg.toList) expectObject

def completed (δ : Dispatch) (r : Realm) (obj : ObjectId) : Effect Bool :=
  followed (method δ obj (.get (key "done") (.object obj))) fun value =>
    success (value.toBoolean r.options.web)

def stepObject (δ : Dispatch) (r : Realm) (it : IteratorRecord) : Effect (Option ObjectId) :=
  followed (nextObject δ it none) fun obj =>
  followed (completed δ r obj) fun done =>
    success (if done then none else some obj)

def stepValue (δ : Dispatch) (r : Realm) (it : IteratorRecord) : Effect (Option Value) :=
  followed (stepObject δ r it) fun
    | none => success none
    | some obj =>
      followed (method δ obj (.get (key "value") (.object obj))) fun value => success (some value)

def record (it : IteratorRecord) (done : α → Bool) (result : Outcome α) :
    IteratorRecord.Reply α :=
  (match result with
    | .error _ => it.finish
    | .ok value => if done value then it.finish else it, result)

def reply (it : IteratorRecord) (done : α → Bool) (p : Effect α) : Effect (IteratorRecord.Reply α) :=
  inspect p fun result => success (record it done result)

/-- An abrupt next call or a non-object result sets [[Done]] before
propagating the failure. Both zero- and one-argument forms are covered. -/
theorem run_next (it : IteratorRecord) (arg : Option Value) :
    run δ (it.next arg) = reply it (fun _ => false) (nextObject δ it arg) := by
  simp only [IteratorRecord.next,Bind.bind,pure,run_inspect,run_call,reply,nextObject,inspect_followed]
  congr 1
  funext outcome
  cases outcome with
  | error => exact run_done _
  | ok value =>
    cases value <;> simp only [expectObject,inspect_success,inspect_failure,run_done] <;> rfl

theorem run_complete (obj : ObjectId) :
    run δ (iteratorComplete r obj) = completed δ r obj := by
  simp only [iteratorComplete,Runtime.get,completed,Bind.bind,pure,run_bind,run_invoke,run_done]

theorem run_step (it : IteratorRecord) :
    run δ (it.step r) = reply it Option.isNone (stepObject δ r it) := by
  simp only [IteratorRecord.step,Bind.bind,pure,run_bind,run_next,reply,followed_inspect,
    stepObject,inspect_followed]
  congr 1
  funext outcome
  cases outcome with
  | error => exact run_done _
  | ok obj =>
    simp only [record,run_inspect,run_complete]
    congr 1
    funext done
    rcases done with err|(_|_) <;> simp only [inspect_success,run_done] <;> rfl

theorem run_stepValue (it : IteratorRecord) :
    run δ (it.stepValue r) = reply it Option.isNone (stepValue δ r it) := by
  simp only [IteratorRecord.stepValue,Bind.bind,pure,run_bind,run_step,reply,followed_inspect,
    stepValue,inspect_followed]
  congr 1
  funext outcome
  rcases outcome with err|(_|obj)
  · exact run_done _
  · simp only [inspect_success]; exact run_done _
  · simp only [record,run_inspect,iteratorValue,Runtime.get,run_invoke,inspect_followed]
    congr 1
    funext result
    cases result <;> simp only [inspect_success,run_done] <;> rfl

theorem run_take (it : IteratorRecord) :
    run δ (it.takeValue r) = stepValue δ r it := by
  simp only [IteratorRecord.takeValue,Bind.bind,run_bind,run_stepValue,reply,followed_inspect]
  exact inspect_end _

theorem iterator_finished :
    Runs δ h (it.stepValue r) final (.ok (updated,.error err)) ↔
      stepValue δ r it h final (.error err) ∧ updated = it.finish := by
  change run δ _ _ _ _ ↔ _
  rw [run_stepValue]
  simp only [reply,inspect,success,Except.ok.injEq,record,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,run,rfl,eq,rfl⟩
    exact ⟨run,eq⟩
  · rintro ⟨run,rfl⟩
    exact ⟨_,_,run,rfl,rfl,rfl⟩

theorem sync_done_false {δ : Dispatch} {r : Realm} {it : IteratorRecord} {h final : Heap}
    (source : Value) (got : sync δ r source h final (.ok it)) : it.done = false := by
  obtain ⟨_,_|fn,_,last⟩ := followed_ok.mp got
  · obtain ⟨_,bad⟩ := last; cases bad
  · simp only [iteratorFrom,followed_ok,success,Except.ok.injEq] at last
    obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := last
    rfl

end Ecma262.Runtime.ArgumentAudit
