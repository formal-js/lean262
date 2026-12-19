module

public import Ecma262.Runtime.IteratorConstructors.Access
public import Ecma262.Runtime.AsyncFromSyncAudit.Failures

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.IteratorConstructors
open ReferenceRecords ArgumentAudit
open AsyncFromSyncAudit (check deliver register run_settle run_check run_attach)
open WeakConstructors (enter)
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {initial r : Realm} {h mid final : Heap} {opts : ScriptSyntax.Options}
  {policy : Option Sort.Policy} {host : Host} {o fn : ObjectId} {m : Method}
  {recv v : Value} {args : List Value} {δ : Dispatch} {cap : PromiseCapability}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- ToObject is used for the property lookup, while both the lookup's
receiver and the receiver of the subsequent call remain the original value. -/
def returnMethod (δ : Dispatch) (r : Realm) (recv : Value) : Effect (Option ObjectId) :=
  followed (objectFor r recv) fun obj =>
  followed (method δ obj (.get (key "return") recv)) fun
    | .undefined | .null => success none
    | .object fn => followed (objectSlot fn) fun cell =>
      if cell.callable then success (some fn) else ReferenceRecords.failure .typeError
    | _ => ReferenceRecords.failure .typeError

theorem run_return (recv : Value) :
    run δ (getMethod r recv (key "return")) = returnMethod δ r recv := by
  simp only [getMethod,getV,returnMethod,Bind.bind,pure,Program.bind_assoc,run_bind,run_object,run_invoke]
  apply congrArg (followed _)
  funext o
  apply congrArg (followed _)
  funext fn
  cases fn <;> first | exact run_raise _ | exact run_done _ | skip
  simp only [run_bind,run_read,run_if,run_done,run_raise]

def dispose (δ : Dispatch) (r : Realm) (recv : Value) : Effect Value :=
  followed (returnMethod δ r recv) fun
    | none => success .undefined
    | some fn => followed (dispatchCall δ (.object fn) recv []) fun _ => success .undefined

theorem run_dispose (recv : Value) :
    run δ (IteratorFn.dispose r recv) = dispose δ r recv := by
  simp only [IteratorFn.dispose,dispose,Bind.bind,pure,run_bind,run_return]
  apply congrArg (followed _)
  funext fn
  cases fn <;> simp only [run_bind,run_done,run_call]

/-- Abrupt lookup, call and PromiseResolve each reject the original
capability. Only a normal wrapped return allocates the discard callback. -/
def asyncBody (δ : Dispatch) (r : Realm) (recv : Value) (cap : PromiseCapability) : Effect Value :=
  inspect (returnMethod δ r recv) fun method =>
  check δ r cap method fun
  | none => deliver δ cap false .undefined
  | some fn =>
    inspect (dispatchCall δ (.object fn) recv []) fun reply =>
    check δ r cap reply fun v =>
    inspect (PromiseAudit.promise δ r r.promiseConstructor v) fun wrapped =>
    check δ r cap wrapped fun obj =>
    followed (run δ (createPromiseClosure r (.thunk .undefined false) 1)) fun yes =>
    register δ r cap obj yes .undefined

theorem run_asyncBody (recv : Value) :
    run δ (AsyncFn.disposeWith r recv cap) = asyncBody δ r recv cap := by
  simp only [AsyncFn.disposeWith,asyncBody,Bind.bind,run_inspect,run_return,run_check]
  apply congrArg (inspect _)
  funext report
  apply congrArg (check _ _ _ _)
  funext fn
  cases fn with
  | none => exact run_settle _
  | some fn =>
    simp only [run_inspect,run_call,run_check,PromiseAudit.run_promise]
    simp only [run_bind,run_attach]

def asyncDispose (δ : Dispatch) (r : Realm) (recv : Value) : Effect Value :=
  followed (PromiseAudit.capability δ r (.object r.promiseConstructor)) (asyncBody δ r recv)

theorem run_asyncDispose (recv : Value) :
    run δ (AsyncFn.dispose r recv) = asyncDispose δ r recv := by
  simp only [AsyncFn.dispose,asyncDispose,Bind.bind,run_bind,PromiseAudit.run_capability,run_asyncBody]

theorem Linked.dispose_iff (link : Linked r h m fn) (code : m.code = .eager .dispose) :
    Runs dispatch h (call (.object fn) recv args) final (.ok v) ↔
      ∃ last, dispose dispatch r recv (enter h r fn) last (.ok v) ∧
        final = {last with contexts := h.contexts} := by
  rw [link.normal_iff,code,←run_dispose]
  rfl

theorem Linked.asyncDispose_iff (link : Linked r h m fn) (code : m.code = .async .dispose) :
    Runs dispatch h (call (.object fn) recv args) final (.ok v) ↔
      ∃ last, asyncDispose dispatch r recv (enter h r fn) last (.ok v) ∧
        final = {last with contexts := h.contexts} := by
  rw [link.normal_iff,code,←run_asyncDispose]
  rfl

theorem Linked.dispose_result (link : Linked r h m fn) (code : m.code = .eager .dispose)
    (ran : Runs dispatch h (call (.object fn) recv args) final (.ok v)) : v = .undefined := by
  obtain ⟨last,body,_⟩ := (link.dispose_iff code).mp ran
  obtain ⟨mid,method,_,done⟩ := followed_ok.mp body
  cases method with
  | none => exact Except.ok.inj done.2
  | some f =>
    obtain ⟨_,_,_,sent⟩ := followed_ok.mp done
    exact Except.ok.inj sent.2

private theorem check_result {out : Outcome α} {k : α → Effect Value}
    (ran : check δ r cap out k h final (.ok v))
    (normal : ∀ x, k x h final (.ok v) → v = .object cap.promise) : v = .object cap.promise := by
  cases out with
  | ok x => exact normal x ran
  | error e =>
    obtain ⟨_,_,_,invoke⟩ := followed_ok.mp ran
    obtain ⟨_,_,_,done⟩ := followed_ok.mp invoke
    exact Except.ok.inj done.2

theorem async_result (ran : asyncBody δ r recv cap h final (.ok v)) :
    v = .object cap.promise := by
  obtain ⟨_,_,_,first⟩ := ran
  refine check_result first ?_
  rintro (_|fn) tail
  · obtain ⟨_,_,_,done⟩ := followed_ok.mp tail
    exact Except.ok.inj done.2
  · obtain ⟨_,_,_,reply⟩ := tail
    refine check_result reply fun _ rest => ?_
    obtain ⟨_,_,_,wrapped⟩ := rest
    refine check_result wrapped fun _ placed => ?_
    obtain ⟨_,_,_,submitted⟩ := followed_ok.mp placed
    obtain ⟨_,_,_,done⟩ := followed_ok.mp submitted
    exact Except.ok.inj done.2

theorem Linked.async_result (link : Linked r h m fn) (code : m.code = .async .dispose)
    (ran : Runs dispatch h (call (.object fn) recv args) final (.ok v)) :
    ∃ mid cap, Runs dispatch (enter h r fn) (newPromiseCapability r (.object r.promiseConstructor))
      mid (.ok cap) ∧ v = .object cap.promise := by
  obtain ⟨last,body,_⟩ := (link.asyncDispose_iff code).mp ran
  obtain ⟨mid,cap,first,next⟩ := followed_ok.mp body
  rw [← PromiseAudit.run_capability] at first
  exact ⟨mid,cap,first,IteratorConstructors.async_result next⟩

theorem discard (code : PromiseAudit.Code r h fn (.promiseClosure (.thunk .undefined false)))
    (recv : Value) (args : List Value) :
    Runs dispatch h (call (.object fn) recv args) h (.ok .undefined) := by
  apply (code.call_iff recv args).mpr
  exact PromiseAudit.States.active_normal.mpr ⟨enter h r fn,.done,rfl⟩

end Ecma262.Runtime.IteratorConstructors
