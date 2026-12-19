import Ecma262.Runtime.PromiseCore

namespace Checks.PromiseCore
open Ecma262 Ecma262.Runtime

variable {δ : Dispatch} {h h' h'' : Heap} {r : Realm} {o f err ctor : ObjectId}
  {c fn : Cell} {fs rs : List PromiseReaction} {handled : Bool} {value : Value}
  {id : RecordId} {cap : PromiseCapability}

theorem new_required (executor : Value) :
    promiseConstructor r none executor = .raise .typeError := rfl

theorem validate_before_get_prototype :
    promiseConstructor r (some ctor) .undefined = .raise .typeError ∧
    newPromiseCapability r .null = .raise .typeError := ⟨rfl,rfl⟩

theorem brand_only (present : h.objects o = some c) :
    Runs δ h (isPromise (.object o)) h (.ok c.hasPromiseState) :=
  .step (.read present) .done

theorem allocated_before_initialization (proto : Option ObjectId) :
    let pending := ordinaryWithSlots proto ["PromiseState"]
    pending.promise = none ∧ Runs δ (h.set o pending) (isPromise (.object o))
      (h.set o pending) (.ok true) :=
  ⟨rfl,.step (.read (Heap.get_set _ _ _)) .done⟩

theorem trigger_in_order (first second : List PromiseReaction) (v : Value) :
    triggerPromiseReactions r (first ++ second) v =
      Program.bind (triggerPromiseReactions r first v)
        (fun _ => triggerPromiseReactions r second v) := by
  induction first with
  | nil => rfl
  | cons reaction rest ih =>
    simp only [List.cons_append,triggerPromiseReactions,bind,Program.bind_assoc,ih]

theorem fulfillment_selects_fulfill (present : h.objects o = some c)
    (slot : c.promise = some ⟨.pending fs rs,handled⟩)
    (enqueued : Runs δ (h.set o {c with promise := some ⟨.fulfilled value,handled⟩})
      (triggerPromiseReactions r fs value) h' (.ok ())) :
    Runs δ h (fulfillPromise r o value) h' (.ok ()) := by
  refine .step (.read present) ?_
  simp only [Program.bind,slot]
  exact .step .resolve (.step (.write present) enqueued)

theorem handled_rejection_skips_tracker (present : h.objects o = some c)
    (slot : c.promise = some ⟨.pending fs rs,true⟩)
    (enqueued : Runs δ (h.set o {c with promise := some ⟨.rejected value,true⟩})
      (triggerPromiseReactions r rs value) h' (.ok ())) :
    Runs δ h (rejectPromise r o value) h' (.ok ()) := by
  refine .step (.read present) ?_
  simp only [Program.bind,slot]
  exact .step .resolve (.step (.write present) enqueued)

theorem unhandled_before_enqueue (present : h.objects o = some c)
    (slot : c.promise = some ⟨.pending fs rs,false⟩)
    (tracked : Runs δ (h.set o {c with promise := some ⟨.rejected value,false⟩})
      (rejectionTracker o false) h' (.ok ()))
    (enqueued : Runs δ h' (triggerPromiseReactions r rs value) h'' (.ok ())) :
    Runs δ h (rejectPromise r o value) h'' (.ok ()) := by
  refine .step (.read present) ?_
  simp only [Program.bind,slot]
  refine .step .resolve (.step (.write present) ?_)
  apply Runs.bind_normal tracked
  exact enqueued

theorem then_appends_both (present : h.objects o = some c)
    (slot : c.promise = some ⟨.pending fs rs,handled⟩) (result : Option PromiseCapability) :
    Runs δ h (performPromiseThen r o .undefined .null result)
      (h.set o {c with promise := some ⟨.pending
        (fs ++ [⟨result,false,none⟩]) (rs ++ [⟨result,true,none⟩]),true⟩})
      (.ok ((result.map (fun k => Value.object k.promise)).getD .undefined)) := by
  refine .step (.read present) ?_
  simp only [Program.bind,slot]
  cases result <;> exact .step .resolve (.step (.write present) .done)

theorem self_resolution_rejects (fresh : h.objects err = none)
    (rejected : Runs δ (h.set err (errorCell (r.errorProto (.native .typeError))))
      (rejectPromise r o (.object err)) h' (.ok ())) :
    Runs δ h (resolvePromiseValue r o (.object o)) h' (.ok ()) := by
  simp only [resolvePromiseValue,Value.sameValue,decide_true,↓reduceIte]
  exact .step (.alloc fresh) rejected

theorem then_getter_throw (different : f ≠ o)
    (readThen : Runs δ h (get f (key "then")) h' (.error (.thrown value)))
    (rejected : Runs δ h' (rejectPromise r o value) h'' (.ok ())) :
    Runs δ h (resolvePromiseValue r o (.object f)) h'' (.ok ()) := by
  simp only [resolvePromiseValue,Value.sameValue,Value.object.injEq,different,
    decide_false,Bool.false_eq_true,↓reduceIte]
  apply Runs.bind_normal readThen.capture
  exact rejected

theorem then_non_callable (different : f ≠ o)
    (readThen : Runs δ h (get f (key "then")) h' (.ok .undefined))
    (fulfilled : Runs δ h' (fulfillPromise r o (.object f)) h'' (.ok ())) :
    Runs δ h (resolvePromiseValue r o (.object f)) h'' (.ok ()) := by
  simp only [resolvePromiseValue,Value.sameValue,Value.object.injEq,different,
    decide_false,Bool.false_eq_true,↓reduceIte]
  apply Runs.bind_normal readThen.capture
  exact fulfilled

def recordUpdated (h : Heap) (id : RecordId) (p : PromiseRecord) : Heap :=
  {h with promiseRecords := fun i => if i = id then some p else h.promiseRecords i}

theorem already_resolved (used : h.promiseRecords id = some (.once none)) (reject : Bool) :
    Runs δ h (promiseResolvingFunction r id reject value) h (.ok .undefined) :=
  .step (.readRecord used) .done

theorem consume_before_resolution (live : h.promiseRecords id = some (.once (some o)))
    (action : Runs δ (recordUpdated h id (.once none))
      (resolvePromiseValue r o value) h' (.ok ())) :
    Runs δ h (promiseResolvingFunction r id false value) h' (.ok .undefined) := by
  refine .step (.readRecord live) (.step (.writeRecord live) ?_)
  apply Runs.bind_normal action
  exact .done

theorem consume_before_rejection (live : h.promiseRecords id = some (.once (some o)))
    (action : Runs δ (recordUpdated h id (.once none))
      (rejectPromise r o value) h' (.ok ())) :
    Runs δ h (promiseResolvingFunction r id true value) h' (.ok .undefined) := by
  refine .step (.readRecord live) (.step (.writeRecord live) ?_)
  apply Runs.bind_normal action
  exact .done

theorem first_call_wins (present : h.objects o = some c)
    (live : h.promiseRecords id = some (.once (some o)))
    (slot : c.promise = some ⟨.pending [] rs,handled⟩) :
    let settled := (recordUpdated h id (.once none)).set o
      {c with promise := some ⟨.fulfilled .undefined,handled⟩}
    Runs δ h (promiseResolvingFunction r id false .undefined) settled (.ok .undefined) ∧
    ∀ reject value, Runs δ settled (promiseResolvingFunction r id reject value)
      settled (.ok .undefined) := by
  constructor
  · apply consume_before_resolution live
    exact fulfillment_selects_fulfill (h := recordUpdated h id (.once none)) present slot .done
  · intro reject v
    apply already_resolved
    simp [Heap.set,recordUpdated]

theorem accepts_executor (empty : h.promiseRecords id = some (.executor .undefined .undefined))
    (resolve reject : Value) :
    Runs δ h (promiseCapabilityExecutor id resolve reject)
      (recordUpdated h id (.executor resolve reject)) (.ok .undefined) :=
  .step (.readRecord empty) (.step (.writeRecord empty) .done)

theorem executor_guard {a b : Value} (stored : h.promiseRecords id = some (.executor a b))
    (used : a ≠ .undefined ∨ b ≠ .undefined) (resolve reject : Value) :
    Runs δ h (promiseCapabilityExecutor id resolve reject) h (.error (.fault .typeError)) := by
  refine .step (.readRecord stored) ?_
  by_cases ha : a = .undefined
  · have hb := used.resolve_left (fun hne => hne ha)
    simp only [Program.bind,ha,hb,ne_eq,not_true_eq_false,↓reduceIte]
    exact .done
  · simp only [Program.bind,ha,ne_eq,not_false_eq_true,↓reduceIte]
    exact .done

theorem reject_then_handle (present : h.objects o = some c)
    (slot : c.promise = some ⟨.rejected value,false⟩) :
    Runs δ h (performPromiseThen r o .undefined .undefined)
      ({h with
        rejectionEvents := h.rejectionEvents ++ [(o,true)]
        promiseJobs := h.promiseJobs ++
          [ScheduledPromiseJob.mk (.reaction ⟨none,true,none⟩ value) none (getActiveScriptOrModule h.contexts)]}.set o
        {c with promise := some ⟨.rejected value,true⟩}) (.ok .undefined) := by
  refine .step (.read present) ?_
  simp only [Program.bind,slot]
  exact .step .resolve (.step .trackRejection (.step .enqueuePromise (.step (.write present) .done)))

theorem already_handled (present : h.objects o = some c)
    (slot : c.promise = some ⟨.rejected value,true⟩) :
    Runs δ h (performPromiseThen r o .undefined .undefined (some cap))
      ({h with promiseJobs := h.promiseJobs ++
          [ScheduledPromiseJob.mk (.reaction ⟨some cap,true,none⟩ value) none (getActiveScriptOrModule h.contexts)]}.set o
        {c with promise := some ⟨.rejected value,true⟩}) (.ok (.object cap.promise)) := by
  refine .step (.read present) ?_
  simp only [Program.bind,slot]
  exact .step .resolve (.step .enqueuePromise (.step (.write present) .done))

theorem callable_then_deferred (different : f ≠ o) {k : ObjectId} {realm : Realm}
    (standard : δ.host.makeJobCallback k = .done none)
    (readThen : Runs δ h (get f (key "then")) h' (.ok (.object k)))
    (present : h'.objects k = some fn) (callable : fn.callable = true)
    (known : fn.realm = some realm) :
    Runs δ h (resolvePromiseValue r o (.object f))
      {h' with promiseJobs := h'.promiseJobs ++
        [⟨.thenable o f {callback := k},some realm,getActiveScriptOrModule h'.contexts⟩]} (.ok ()) := by
  simp only [resolvePromiseValue,Value.sameValue,Value.object.injEq,different,
    decide_false,Bool.false_eq_true,↓reduceIte]
  apply Runs.bind_normal readThen.capture
  refine .step (.read present) ?_
  simp only [Program.bind,callable]
  apply Runs.bind_normal (JobCallback.unchanged_make r.browser k standard)
  refine .loop (response := .ok realm) (h' := h') (.stop (.step (.read present) ?_))
    (.step .enqueuePromise .done)
  simp only [Program.bind,known]
  exact .done

theorem constructor_forwards_exception {proto resolve reject : ObjectId}
    {created thrown result : Heap} {ret : Value}
    (present : h.objects f = some fn) (callable : fn.callable = true)
    (inherited : Runs δ h (getPrototypeFromConstructor r ctor Realm.promiseProto) h' (.ok proto))
    (fresh : h'.objects o = none)
    (built : Runs δ (h'.set o {base := Ordinary.create (some proto),promise := some {}})
      (createResolvingFunctions r o) created (.ok (resolve,reject)))
    (executor : Runs δ created (call (.object f) .undefined [.object resolve,.object reject])
      thrown (.error (.thrown value)))
    (rejected : Runs δ thrown (call (.object reject) .undefined [value]) result (.ok ret)) :
    Runs δ h (promiseConstructor r (some ctor) (.object f)) result (.ok o) := by
  refine .step (.read present) ?_
  simp only [Program.bind,callable]
  apply Runs.bind_normal inherited
  refine .step (.alloc fresh) ?_
  apply Runs.bind_normal built
  apply Runs.bind_normal executor.capture
  apply Runs.bind_normal rejected
  exact .done

theorem capability_subclass {executor resolve reject : ObjectId}
    {resolveCell rejectCell : Cell}
    (present : h.objects ctor = some c) (constructible : c.constructor = true)
    (fresh : h.promiseRecords id = none)
    (created : Runs δ (recordUpdated h id (.executor .undefined .undefined))
      (createPromiseClosure r (.executor id) 2) h' (.ok executor))
    (subclass : Runs δ h' (construct ctor [.object executor]) h'' (.ok o))
    (stored : h''.promiseRecords id = some (.executor (.object resolve) (.object reject)))
    (foundResolve : h''.objects resolve = some resolveCell) (first : resolveCell.callable = true)
    (foundReject : h''.objects reject = some rejectCell) (second : rejectCell.callable = true) :
    Runs δ h (newPromiseCapability r (.object ctor)) h'' (.ok ⟨o,resolve,reject⟩) := by
  refine .step (.read present) ?_
  simp only [Program.bind,constructible]
  refine .step (.newRecord fresh) ?_
  apply Runs.bind_normal created
  apply Runs.bind_normal subclass
  refine .step (.readRecord stored) (.step (.read foundResolve) ?_)
  simp only [Program.bind,first]
  refine .step (.read foundReject) ?_
  simp only [Program.bind,second]
  exact .done

theorem no_executor_invocation {executor : ObjectId}
    (present : h.objects ctor = some c) (constructible : c.constructor = true)
    (fresh : h.promiseRecords id = none)
    (created : Runs δ (recordUpdated h id (.executor .undefined .undefined))
      (createPromiseClosure r (.executor id) 2) h' (.ok executor))
    (subclass : Runs δ h' (construct ctor [.object executor]) h'' (.ok o))
    (unchanged : h''.promiseRecords id = some (.executor .undefined .undefined)) :
    Runs δ h (newPromiseCapability r (.object ctor)) h'' (.error (.fault .typeError)) := by
  refine .step (.read present) ?_
  simp only [Program.bind,constructible]
  refine .step (.newRecord fresh) ?_
  apply Runs.bind_normal created
  apply Runs.bind_normal subclass
  exact .step (.readRecord unchanged) .done

end Checks.PromiseCore
