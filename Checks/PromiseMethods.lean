import Ecma262.Runtime.PromiseMethods

namespace Checks.PromiseMethods
open Ecma262 Ecma262.Runtime
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable (r : Realm) {δ : Dispatch} {h h₁ h₂ h' : Heap} {p ctor fn : ObjectId} {c : Cell}

theorem resolve_requires_object (x : Value) :
    promiseMethod r .resolve .null [x] = .raise .typeError := rfl

theorem try_requires_object (fn : Value) (args : List Value) :
    promiseMethod r .tryCall .undefined (fn :: args) = .raise .typeError := rfl

theorem finally_normal (v : Value) : promiseThunk v false = .done v := rfl

theorem finally_throw (v : Value) : promiseThunk v true = .fail (.thrown v) := rfl

theorem finally_cleanup_throws (err : Abrupt) (v : Value) (reject : Bool)
    (threw : Runs δ h (call (.object fn) .undefined []) h' (.error err)) :
    Runs δ h (promiseFinally r ctor fn reject v) h' (.error err) := by
  apply Runs.bind_abrupt threw

theorem then_checks_brand (args : List Value) (live : h.objects p = some c)
    (absent : c.hasPromiseState = false) :
    Runs δ h (promiseMethod r .thenDo (.object p) args) h (.error (.fault .typeError)) := by
  refine .step (.read live) ?_
  simp only [Program.bind,absent]
  exact .done

theorem get_constructor_throws (err : Abrupt) (slots : PromiseSlots) (live : h.objects p = some c)
    (genuine : c.promise = some slots)
    (threw : Executes δ h (.invoke p (.get (key "constructor") (.object p))) h' (.error err)) :
    Runs δ h (promiseResolve r ctor (.object p)) h' (.error err) := by
  refine .step (.read live) ?_
  simp only [Program.bind,Cell.hasPromiseState,genuine,Option.isSome_some,Bool.true_or]
  exact .step threw .done

theorem resolve_identity (slots : PromiseSlots) (live : h.objects p = some c)
    (genuine : c.promise = some slots)
    (found : Executes δ h (.invoke p (.get (key "constructor") (.object p))) h' (.ok (.object ctor))) :
    Runs δ h (promiseResolve r ctor (.object p)) h' (.ok p) := by
  refine .step (.read live) ?_
  simp only [Program.bind,Cell.hasPromiseState,genuine,Option.isSome_some,Bool.true_or]
  refine .step found ?_
  simp only [Program.bind,↓reduceIte]
  exact .done

theorem try_preserves_identity (callback : Value) (args : List Value) (slots : PromiseSlots)
    (called : Runs δ h (call callback .undefined args) h₁ (.ok (.object p)))
    (live : h₁.objects p = some c) (genuine : c.promise = some slots)
    (found : Executes δ h₁ (.invoke p (.get (key "constructor") (.object p))) h' (.ok (.object ctor))) :
    Runs δ h (promiseMethod r .tryCall (.object ctor) (callback :: args)) h' (.ok (.object p)) := by
  simp only [promiseMethod,PromiseFn.tryCall,argument,requireObject,List.tail_cons,List.getElem?_cons_zero,
    Option.getD_some,bind,Program.done,Program.bind]
  apply Runs.bind_normal called.capture
  apply Runs.bind_normal (resolve_identity r slots live genuine found)
  exact .done

theorem try_rejects_thrown_value (callback : Value) (args : List Value) (reason ignored : Value)
    (cap : PromiseCapability)
    (called : Runs δ h (call callback .undefined args) h₁ (.error (.thrown reason)))
    (created : Runs δ h₁ (newPromiseCapability r (.object ctor)) h₂ (.ok cap))
    (rejected : Runs δ h₂ (call (.object cap.reject) .undefined [reason]) h' (.ok ignored)) :
    Runs δ h (promiseMethod r .tryCall (.object ctor) (callback :: args)) h' (.ok (.object cap.promise)) := by
  simp only [promiseMethod,PromiseFn.tryCall,argument,requireObject,List.tail_cons,List.getElem?_cons_zero,
    Option.getD_some,bind,Program.done,Program.bind]
  apply Runs.bind_normal called.capture
  change Runs δ h₁ (PromiseFn.reject r (.object ctor) reason) h' _
  apply Runs.bind_normal created
  apply Runs.bind_normal rejected
  exact .done

theorem catch_forwards (handler : Value) (out : Outcome Value)
    (lookup : Executes δ h (.invoke p (.get (key "then") (.object p))) h₁ (.ok (.object fn)))
    (forward : Runs δ h₁ (call (.object fn) (.object p) [.undefined,handler]) h' out) :
    Runs δ h (promiseMethod r .catchError (.object p) [handler]) h' out :=
  .step lookup forward

theorem finally_noncallable (out : Outcome Value)
    (species : Executes δ h (.invoke p (.get (key "constructor") (.object p))) h₁ (.ok .undefined))
    (lookup : Executes δ h₁ (.invoke p (.get (key "then") (.object p))) h₂ (.ok (.object fn)))
    (forward : Runs δ h₂ (call (.object fn) (.object p) [.null,.null]) h' out) :
    Runs δ h (promiseMethod r .finallyDo (.object p) [.null]) h' out := by
  exact .step species (.step lookup forward)

theorem resolvers_shape (cap : PromiseCapability) (obj : ObjectId) (fresh : h.objects obj = none) :
    let base := Ordinary.create (some r.objectProto)
    let first := base.put (key "promise") ⟨.data (.object cap.promise) true,true,true⟩
    let second := first.put (key "resolve") ⟨.data (.object cap.resolve) true,true,true⟩
    let third := second.put (key "reject") ⟨.data (.object cap.reject) true,true,true⟩
    let h₁ := h.set obj {base}
    let h₂ := h₁.set obj {base := first}
    let h₃ := h₂.set obj {base := second}
    Runs (objectDispatch r) h (PromiseFn.resolversObject r cap)
      (h₃.set obj {base := third}) (.ok (.object obj)) := by
  intro base first second third h₁ h₂ h₃
  have one : h₁.objects obj = some {base} := Heap.get_set _ _ _
  have two : h₂.objects obj = some {base := first} := Heap.get_set _ _ _
  have three : h₃.objects obj = some {base := second} := Heap.get_set _ _ _
  refine .step (.alloc fresh) ?_
  refine .step (.invoke one (body := saveChange obj {base} (true,first)) rfl
    (.step (.write one) .done)) ?_
  refine .step (.invoke two (body := saveChange obj {base := first} (true,second)) rfl
    (.step (.write two) .done)) ?_
  exact .step (.invoke three (body := saveChange obj {base := second} (true,third)) rfl
    (.step (.write three) .done)) .done

theorem cleanup_chains_fulfillment_only (result v : Value) (reject : Bool) (h₃ : Heap)
    (thunk : ObjectId) (out : Outcome Value)
    (cleanup : Runs δ h (call (.object fn) .undefined []) h₁ (.ok result))
    (resolved : Runs δ h₁ (promiseResolve r ctor result) h₂ (.ok p))
    (created : Runs δ h₂ (createPromiseClosure r (.thunk v reject) 0) h₃ (.ok thunk))
    (chained : Runs δ h₃ (invokeValue r (.object p) (key "then") [.object thunk]) h' out) :
    Runs δ h (promiseFinally r ctor fn reject v) h' out := by
  apply Runs.bind_normal cleanup
  apply Runs.bind_normal resolved
  apply Runs.bind_normal created
  exact chained

theorem then_pending (slots : PromiseSlots) (live : h.objects p = some c)
    (genuine : c.promise = some slots)
    (species : Runs δ h (speciesConstructor r p r.promiseConstructor) h₁ (.ok ctor))
    (cap : PromiseCapability)
    (created : Runs δ h₁ (newPromiseCapability r (.object ctor)) h₂ (.ok cap))
    (after : Cell) (still : h₂.objects p = some after) (fs rs : List PromiseReaction)
    (pending : after.promise = some {state := .pending fs rs}) :
    let next := PromiseState.pending (fs ++ [⟨some cap,false,none⟩]) (rs ++ [⟨some cap,true,none⟩])
    Runs δ h (promiseMethod r .thenDo (.object p) [])
      (h₂.set p {after with promise := some {state := next,handled := true}}) (.ok (.object cap.promise)) := by
  intro next
  refine .step (.read live) ?_
  simp only [Program.bind,Cell.hasPromiseState,genuine,Option.isSome_some,Bool.true_or,
    ↓reduceIte,bind,pure,Program.done,requireObject]
  apply Runs.bind_normal species
  apply Runs.bind_normal created
  refine .step (.read still) ?_
  simp only [Program.bind,pending]
  exact .step .resolve (.step (.write still) .done)

theorem rejection_callback_can_throw (cap : PromiseCapability) (reason : Value) (err : Abrupt)
    (created : Runs δ h (newPromiseCapability r (.object ctor)) h₁ (.ok cap))
    (threw : Runs δ h₁ (call (.object cap.reject) .undefined [reason]) h' (.error err)) :
    Runs δ h (promiseMethod r .reject (.object ctor) [reason]) h' (.error err) := by
  apply Runs.bind_normal created
  apply Runs.bind_abrupt threw

theorem resolve_non_promise_object (cap : PromiseCapability) (ignored : Value)
    (live : h.objects p = some c) (nonPromise : c.hasPromiseState = false)
    (created : Runs δ h (newPromiseCapability r (.object ctor)) h₁ (.ok cap))
    (called : Runs δ h₁ (call (.object cap.resolve) .undefined [.object p]) h' (.ok ignored)) :
    Runs δ h (promiseResolve r ctor (.object p)) h' (.ok cap.promise) := by
  refine .step (.read live) ?_
  simp only [Program.bind,nonPromise,Bool.false_eq_true,↓reduceIte,bind,pure,Program.done]
  apply Runs.bind_normal created
  apply Runs.bind_normal called
  exact .done

end Checks.PromiseMethods
