import Ecma262.Runtime.AsyncIterator

namespace Checks.AsyncIterator
open Ecma262 Ecma262.Runtime

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable (r : Realm) {δ : Dispatch} {h h₁ h₂ h₃ h₄ h₅ h₆ : Heap}
  {source method sync wrapper result promise next : ObjectId}

def callable : Cell := {base := Ordinary.create none, callable := true}

theorem sync_agrees (v : Value) :
    getIteratorByKind r v false = getIterator r v none := by
  simp [getIteratorByKind,getIterator]

theorem async_agrees (v : Value) (waitFor : AwaitOp) :
    getIteratorByKind r v true = getIterator r v (some (asyncIteration r waitFor)) := rfl

theorem async_identity (recv : Value) (args : List Value) :
    asyncIterator r .identity recv args = .done recv := rfl

theorem bad_async_method_no_fallback
    (lookup : Executes δ h (.invoke source (.get (.sym r.asyncIteratorSymbol) (.object source)))
      h₁ (.ok (.boolean false))) :
    Runs δ h (getIteratorByKind r (.object source) true) h₁ (.error (.fault .typeError)) :=
  .step lookup .done

def wrapperCell (r : Realm) (it : IteratorRecord) : Cell :=
  {base := Ordinary.create (some r.asyncFromSyncIteratorProto), syncIterator := some it}

/-- A null async method leads to a synchronous lookup and then a distinct
lookup of next on the newly allocated wrapper. -/
theorem fallback (syncNext asyncNext : Value)
    (asyncGet : Executes δ h (.invoke source (.get (.sym r.asyncIteratorSymbol) (.object source)))
      h₁ (.ok .null))
    (syncGet : Executes δ h₁ (.invoke source (.get (.sym r.iteratorSymbol) (.object source)))
      h₂ (.ok (.object method)))
    (ok : h₂.objects method = some callable)
    (openSync : Executes δ h₂ (.invoke method (.call (.object source) []))
      h₃ (.ok (.object sync)))
    (getNext : Executes δ h₃ (.invoke sync (.get (key "next") (.object sync))) h₄ (.ok syncNext))
    (fresh : h₄.objects wrapper = none)
    (wrapNext : Executes δ (h₄.set wrapper (wrapperCell r ⟨sync,syncNext,false⟩))
      (.invoke wrapper (.get (key "next") (.object wrapper))) h₅ (.ok asyncNext)) :
    Runs δ h (getIteratorByKind r (.object source) true) h₅
      (.ok ⟨wrapper,asyncNext,false⟩) := by
  refine .step asyncGet (.step syncGet (.step (.read ok) (.step (.read ok) ?_)))
  exact .step openSync (.step getNext (.step (.alloc fresh) (.step wrapNext .done)))

theorem rejection_preserved (it : IteratorRecord) (reason : Value) (cleanupFailure : Abrupt)
    (lookup : Executes δ h (.invoke it.iterator (.get (key "return") (.object it.iterator)))
      h₁ (.error cleanupFailure)) :
    Runs δ h (asyncCloseIterator r it reason) h₁ (.error (.thrown reason)) :=
  .step lookup .done

theorem close_waits (it : IteratorRecord) (waitFor : AwaitOp) (pending reason resultValue : Value)
    (lookup : Executes δ h (.invoke it.iterator (.get (key "return") (.object it.iterator)))
      h₁ (.ok (.object method)))
    (ok : h₁.objects method = some callable)
    (invokeReturn : Executes δ h₁ (.invoke method (.call (.object it.iterator) [])) h₂
      (.ok resultValue))
    (waited : Runs δ h₂ (waitFor resultValue) h₃ (.error (.thrown reason))) :
    Runs δ h (asyncIteratorClose it r (α := Value) (.error (.thrown pending)) waitFor)
      h₃ (.error (.thrown pending)) := by
  have close : Runs δ h (do
      let some f ← getMethod r (.object it.iterator) (key "return") | return none
      let value ← call (.object f) (.object it.iterator)
      return some (← waitFor value)) h₃ (.error (.thrown reason)) := by
    refine .step lookup (.step (.read ok) (.step (.read ok) (.step invokeReturn ?_)))
    apply Runs.bind_abrupt waited
  exact Runs.bind_normal (k := fun inner => Program.endWith
    (IteratorRecord.closeDecision (.error (.thrown pending)) inner)) close.capture .done

variable (cap : PromiseCapability)

theorem dispose_missing_return
    (lookup : Executes δ h (.invoke source (.get (key "return") (.object source))) h₁
      (.ok .undefined))
    (ok : h₁.objects cap.resolve = some callable)
    (resolve : Executes δ h₁ (.invoke cap.resolve (.call .undefined [.undefined])) h₂
      (.ok .undefined)) :
    Runs δ h (AsyncFn.disposeWith r (.object source) cap) h₂ (.ok (.object cap.promise)) :=
  .step lookup (.step (.read ok) (.step resolve .done))

/-- Missing throw triggers a synchronous close. If closing fails, the
rejection is the actual error from the close, even with a supplied arg. -/
theorem throw_close_failure (it : IteratorRecord) (arg : Option Value) (reason : Value)
    (lookup : Executes δ h (.invoke it.iterator (.get (key "throw") (.object it.iterator)))
      h₁ (.ok .undefined))
    (cleanup : Executes δ h₁ (.invoke it.iterator (.get (key "return") (.object it.iterator)))
      h₂ (.error (.thrown reason)))
    (ok : h₂.objects cap.reject = some callable)
    (reject : Executes δ h₂ (.invoke cap.reject (.call .undefined [reason])) h₃
      (.ok .undefined)) :
    Runs δ h (AsyncFn.throwWith r cap it arg) h₃ (.ok (.object cap.promise)) :=
  .step lookup (.step cleanup (.step (.read ok) (.step reject .done)))

theorem next_rejects_and_marks_done (arg : Option Value) (reason : Value)
    (ok : h.objects next = some callable)
    (step : Executes δ h (.invoke next (.call (.object sync) arg.toList)) h₁
      (.error (.thrown reason)))
    (present : h₁.objects wrapper = some (wrapperCell r ⟨sync,.object next,false⟩))
    (valid : (h₁.set wrapper (wrapperCell r ⟨sync,.object next,true⟩)).objects cap.reject =
      some callable)
    (reject : Executes δ (h₁.set wrapper (wrapperCell r ⟨sync,.object next,true⟩))
      (.invoke cap.reject (.call .undefined [reason])) h₂ (.ok .undefined)) :
    Runs δ h (AsyncFn.nextWith r wrapper cap ⟨sync,.object next,false⟩ arg)
      h₂ (.ok (.object cap.promise)) := by
  refine .step (.read ok) (.step step (.step (.read present) (.step (.write present) ?_)))
  exact .step (.read valid) (.step reject .done)

theorem value_getter_failure_without_close (it : IteratorRecord) (reason : Value)
    (done : Executes δ h (.invoke result (.get (key "done") (.object result))) h₁
      (.ok (.boolean false)))
    (value : Executes δ h₁ (.invoke result (.get (key "value") (.object result))) h₂
      (.error (.thrown reason)))
    (ok : h₂.objects cap.reject = some callable)
    (reject : Executes δ h₂ (.invoke cap.reject (.call .undefined [reason])) h₃
      (.ok .undefined)) :
    Runs δ h (asyncFromSyncIteratorContinuation r result cap it true) h₃
      (.ok (.object cap.promise)) :=
  .step done (.step value (.step (.read ok) (.step reject .done)))

theorem promise_constructor_getter_failure_closes (it : IteratorRecord) (reason : Value)
    (done : Executes δ h (.invoke result (.get (key "done") (.object result))) h₁
      (.ok (.boolean false)))
    (value : Executes δ h₁ (.invoke result (.get (key "value") (.object result))) h₂
      (.ok (.object promise)))
    (genuine : h₂.objects promise = some {base := Ordinary.create none, promise := some {}})
    (ctor : Executes δ h₂ (.invoke promise (.get (key "constructor") (.object promise))) h₃
      (.error (.thrown reason)))
    (close : Executes δ h₃ (.invoke it.iterator (.get (key "return") (.object it.iterator)))
      h₄ (.ok .undefined))
    (ok : h₄.objects cap.reject = some callable)
    (reject : Executes δ h₄ (.invoke cap.reject (.call .undefined [reason])) h₅
      (.ok .undefined)) :
    Runs δ h (asyncFromSyncIteratorContinuation r result cap it true) h₅
      (.ok (.object cap.promise)) := by
  refine .step done (.step value (.step (.read genuine) (.step ctor ?_)))
  exact .step close (.step (.read ok) (.step reject .done))

/-- The same PromiseResolve failure does not cause a second return call
when the adapter was resuming via its return method. -/
theorem return_does_not_close_again (it : IteratorRecord) (reason : Value)
    (done : Executes δ h (.invoke result (.get (key "done") (.object result))) h₁
      (.ok (.boolean false)))
    (value : Executes δ h₁ (.invoke result (.get (key "value") (.object result))) h₂
      (.ok (.object promise)))
    (genuine : h₂.objects promise = some {base := Ordinary.create none, promise := some {}})
    (ctor : Executes δ h₂ (.invoke promise (.get (key "constructor") (.object promise))) h₃
      (.error (.thrown reason)))
    (ok : h₃.objects cap.reject = some callable)
    (reject : Executes δ h₃ (.invoke cap.reject (.call .undefined [reason])) h₄
      (.ok .undefined)) :
    Runs δ h (asyncFromSyncIteratorContinuation r result cap it false) h₄
      (.ok (.object cap.promise)) := by
  refine .step done (.step value (.step (.read genuine) (.step ctor ?_)))
  exact .step (.read ok) (.step reject .done)

/-- A pending wrapped value receives the two different reactions, with
the adapter's own capability, and is marked handled. -/
theorem pending_handlers (fulfilled rejected : ObjectId) (fs rs : List PromiseReaction)
    (standard : ∀ fn, δ.host.makeJobCallback fn = .done none)
    (a : h.objects fulfilled = some callable)
    (b : h.objects rejected = some callable)
    (pending : h.objects promise = some {
      base := Ordinary.create none,
      promise := some {state := .pending fs rs}}) :
    let nextFs := fs ++ [PromiseReaction.mk (some cap) false (some {callback := fulfilled})]
    let nextRs := rs ++ [PromiseReaction.mk (some cap) true (some {callback := rejected})]
    Runs δ h (AsyncFn.attach r cap promise fulfilled (.object rejected))
      (h.set promise {base := Ordinary.create none, promise := some {
        state := .pending nextFs nextRs, handled := true}}) (.ok (.object cap.promise)) := by
  intro nextFs nextRs
  unfold AsyncFn.attach performPromiseThen promiseHandler
  cases r.browser with
  | false =>
    exact .step (.read a) (.step (.read b) (.step (.read pending)
      (.step .resolve (.step (.write pending) .done))))
  | true =>
    refine .step (.read a) (.step (.makeJobCallback (h' := h) (token := none) ?_) ?_)
    · rw [standard]; exact .done
    refine .step (.read b) (.step (.makeJobCallback (h' := h) (token := none) ?_) ?_)
    · rw [standard]; exact .done
    exact .step (.read pending) (.step .resolve (.step (.write pending) .done))

end Checks.AsyncIterator
