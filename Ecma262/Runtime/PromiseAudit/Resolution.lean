module

public import Ecma262.Runtime.PromiseAudit.Intrinsic

@[expose] public section

namespace Ecma262.Runtime.PromiseAudit
open ReferenceRecords
open ArgumentAudit (inspect run_inspect expectObject run_object_required)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {δ : Dispatch} {r : Realm} {h f : Heap} {obj target : ObjectId} {exec : Value}

/-- On a normal return the result is exactly the identity allocated
before user code. The initial cell need not be the cell left by that code. -/
theorem executed (obj : ObjectId) (exec : Value) :
    execute δ r exec obj h f (.ok target) →
      target = obj := by
  intro ok
  obtain ⟨_,_,_,_,report,_,tail⟩ := followed_ok.mp ok
  cases report
  · obtain ⟨_,_,_,last⟩ := followed_ok.mp tail
    obtain ⟨_,_,_,_,eq⟩ := followed_ok.mp last
    exact Except.ok.inj eq
  · exact Except.ok.inj tail.2

theorem created :
    Runs δ h (promiseConstructor r (some target) exec) f (.ok obj) ↔
      ∃ fn mid proto, exec = .object fn ∧ Has h Cell.callable fn ∧
        select δ r target h mid (.ok proto) ∧ mid.objects obj = none ∧
        execute δ r exec obj (mid.set obj (initial proto)) f (.ok obj) := by
  change run _ _ _ _ _ ↔ _
  rw [run_create,create,followed_ok]
  constructor
  · rintro ⟨_,ok,test,body⟩
    cases ok
    · cases body.2
    obtain ⟨rfl,fn,rfl,valid⟩ := positive.mp test
    obtain ⟨mid,proto,read,next⟩ := followed_ok.mp body
    obtain ⟨_,_,⟨_,free,rfl,e⟩,tail⟩ := followed_ok.mp next
    cases e
    cases executed _ _ tail
    exact ⟨_,_,_,rfl,valid,read,free,tail⟩
  · rintro ⟨_,_,_,rfl,valid,read,free,tail⟩
    exact ⟨_,true,positive.mpr ⟨rfl,_,rfl,valid⟩,
      .inl ⟨_,_,read,.inl ⟨_,_,⟨_,free,rfl,rfl⟩,tail⟩⟩⟩

theorem not_callable (test : Runs δ h (isCallable exec) h (.ok false)) :
    Runs δ h (promiseConstructor r (some target) exec) h (.error (.fault .typeError)) := by
  change run _ _ _ _ _ at test ⊢
  rw [run_callable] at test
  rw [run_create,create]
  exact .inl ⟨h,false,test,rfl,rfl⟩

def retrieved (δ : Dispatch) (r : Realm) (obj other : ObjectId) : Outcome Value → Effect Unit
  | .error err => followed (run δ (thrownValue r err)) fun reason =>
      run δ (rejectPromise r obj reason)
  | .ok thenAction =>
    followed (slot Cell.callable thenAction) fun ok =>
    if ok then
      followed (expectObject thenAction) fun fn =>
      followed (run δ (hostMakeJobCallback r.browser fn)) fun callback =>
      run δ (enqueueThenable r obj other callback)
    else run δ (fulfillPromise r obj (.object other))

def resolveValue (δ : Dispatch) (r : Realm) (obj : ObjectId) (v : Value) : Effect Unit :=
  if v.sameValue (.object obj) then
    followed (allocate (errorCell (r.errorProto (.native .typeError)))) fun err =>
      run δ (rejectPromise r obj (.object err))
  else match v with
    | .object other => inspect (method δ other (.get (key "then") (.object other))) (retrieved δ r obj other)
    | _ => run δ (fulfillPromise r obj v)

theorem run_resolution (v : Value) :
    run δ (resolvePromiseValue r obj v) = resolveValue δ r obj v := by
  simp only [resolvePromiseValue,resolveValue,Bind.bind,Runtime.get,run_if]
  split
  · simp only [run_bind,run_alloc]
  cases v <;> try rfl
  rw [run_inspect,run_invoke]
  apply congrArg (inspect _)
  funext report
  cases report <;> simp only [retrieved,run_bind,run_callable,run_if,run_object_required]

def useCapability (δ : Dispatch) (r : Realm) (ctor : ObjectId) (x : Value) : Effect ObjectId :=
  followed (capability δ r (.object ctor)) fun cap =>
  followed (dispatchCall δ (.object cap.resolve) .undefined [x]) fun _ => success cap.promise

def promise (δ : Dispatch) (r : Realm) (ctor : ObjectId) (x : Value) : Effect ObjectId :=
  followed (slot Cell.hasPromiseState x) fun genuine =>
    if genuine then
      followed (expectObject x) fun obj =>
      followed (method δ obj (.get (key "constructor") x)) fun value =>
        if value = .object ctor then success obj else useCapability δ r ctor x
    else useCapability δ r ctor x

theorem run_promise (ctor : ObjectId) (x : Value) :
    run δ (promiseResolve r ctor x) = promise δ r ctor x := by
  simp only [promiseResolve,promise,Runtime.get,useCapability,Bind.bind,pure,run_bind,brand,run_if,
    run_object_required,run_invoke,run_capability,run_call,run_done]
  cases x <;> simp only [slot,followed_success,Bool.false_eq_true,ite_false,expectObject]

theorem static_resolve (recv x : Value) :
    run δ (PromiseFn.resolve r recv x) =
      followed (expectObject recv) fun ctor =>
      followed (promise δ r ctor x) fun result => success (.object result) := by
  simp only [PromiseFn.resolve,Bind.bind,pure,run_bind,run_object_required,run_promise,run_done]

def rejected (δ : Dispatch) (r : Realm) (recv reason : Value) : Effect Value :=
  followed (capability δ r recv) fun cap =>
  followed (dispatchCall δ (.object cap.reject) .undefined [reason]) fun _ => success (.object cap.promise)

theorem static_reject (recv reason : Value) :
    run δ (PromiseFn.reject r recv reason) = rejected δ r recv reason := by
  simp only [PromiseFn.reject,rejected,Bind.bind,pure,run_bind,run_capability,run_call,run_done]

theorem static_try (recv callback : Value) (args : List Value) :
    run δ (PromiseFn.tryCall r recv callback args) =
      followed (expectObject recv) fun ctor =>
      inspect (dispatchCall δ callback .undefined args) fun
        | .error err => followed (run δ (thrownValue r err)) fun reason => rejected δ r recv reason
        | .ok x => followed (promise δ r ctor x) fun result => success (.object result) := by
  unfold PromiseFn.tryCall
  rw [show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,run_bind,run_object_required]
  apply congrArg (followed _)
  funext ctor
  simp only [Bind.bind]
  rw [run_inspect,run_call]
  apply congrArg (inspect _)
  funext report
  cases report <;> simp only [pure,run_bind,run_promise,run_done,static_reject]

theorem static_resolvers (recv : Value) :
    run δ (PromiseFn.withResolvers r recv) =
      followed (capability δ r recv) fun cap => run δ (PromiseFn.resolversObject r cap) := by
  simp only [PromiseFn.withResolvers,Bind.bind,run_bind,run_capability]

end Ecma262.Runtime.PromiseAudit
