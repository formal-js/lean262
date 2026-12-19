import Ecma262.Runtime.AsyncGenerator

namespace Checks.AsyncGenerator
open Ecma262 Ecma262.Runtime

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {h h₁ h₂ h₃ h₄ h₅ : Heap} {r : Realm} {g : ObjectId}
  {cap : PromiseCapability} {v error : Value} {c : Cell} {ctx : ExecutionContext}

def cell (base : Cell) (state : GeneratorState) (queue : List GeneratorRequest) : Cell :=
  {base with generatorSlots := some {asynchronous := true,state,queue}}

def draining (base : Cell) (q : List GeneratorRequest) := cell base .drainingQueue q

theorem synchronous_rejected (state : GeneratorState)
    (present : h.objects g = some {c with generatorSlots := some {asynchronous := false,state}}) :
    Runs δ h (asyncGeneratorValidate (.object g) none) h (.error (.fault .typeError)) :=
  .step (.read present) .done

theorem brand_required (name : JSString)
    (present : h.objects g = some {c with
      generatorSlots := some {asynchronous := true,brand := some name}}) :
    Runs δ h (asyncGeneratorValidate (.object g) none) h (.error (.fault .typeError)) :=
  .step (.read present) .done

theorem all_states_valid (state : GeneratorState) (q : List GeneratorRequest)
    (present : h.objects g = some (cell c state q)) :
    Runs δ h (asyncGeneratorValidate (.object g) none) h (.ok ()) :=
  .step (.read present) .done

theorem reject_invalid_receiver (method : GeneratorMethod) (err : ObjectId)
    (created : Runs δ h (newIntrinsicCapability r) h₁ (.ok cap))
    (fresh : h₁.objects err = none)
    (rejected : Runs δ (h₁.set err (errorCell (r.errorProto (.native .typeError))))
      (call (.object cap.reject) .undefined [.object err]) h₂ (.ok .undefined)) :
    Runs δ h (asyncGeneratorMethod r method .null v) h₂ (.ok (.object cap.promise)) := by
  apply Runs.bind_normal created
  refine .step (.alloc fresh) ?_
  apply Runs.bind_normal rejected
  exact .done

theorem enqueue_fifo (state : GeneratorState) (q : List GeneratorRequest)
    (method : GeneratorMethod) (present : h.objects g = some (cell c state q)) :
    Runs δ h (asyncGeneratorEnqueue g method v cap)
      (h.set g (cell c state (q ++ [⟨method,v,cap⟩]))) (.ok ()) :=
  .step (.read present) (.step .resolve (.step (.write present) .done))

theorem executing_enqueues (q : List GeneratorRequest) (method : GeneratorMethod)
    (created : Runs δ h (newIntrinsicCapability r) h₁ (.ok cap))
    (present : h₁.objects g = some (cell c .executing q)) :
    Runs δ h (asyncGeneratorMethod r method (.object g) v)
      (h₁.set g (cell c .executing (q ++ [⟨method,v,cap⟩]))) (.ok (.object cap.promise)) := by
  apply Runs.bind_normal created
  refine .step (.read present) ?_
  cases method with
  | next | throwValue =>
    exact .step (.read present) (.step .resolve (.step (.read present)
      (.step .resolve (.step (.write present) .done))))
  | returnValue =>
    exact .step (.read present) (.step .resolve (.step (.write present)
      (.step (.read (Heap.get_set ..)) (.step .resolve .done))))

theorem draining_enqueues (q : List GeneratorRequest) (method : GeneratorMethod)
    (created : Runs δ h (newIntrinsicCapability r) h₁ (.ok cap))
    (present : h₁.objects g = some (draining c q)) :
    Runs δ h (asyncGeneratorMethod r method (.object g) v)
      (h₁.set g (draining c (q ++ [⟨method,v,cap⟩]))) (.ok (.object cap.promise)) := by
  apply Runs.bind_normal created
  refine .step (.read present) ?_
  cases method with
  | next | throwValue =>
    exact .step (.read present) (.step .resolve (.step (.read present)
      (.step .resolve (.step (.write present) .done))))
  | returnValue =>
    exact .step (.read present) (.step .resolve (.step (.write present)
      (.step (.read (Heap.get_set ..)) (.step .resolve .done))))

theorem completed_next (present : h.objects g = some (cell c .completed []))
    (done : Runs δ h (completeGeneratorRequest r cap (.ok .undefined) true none) h₁ (.ok ())) :
    Runs δ h (Runtime.AsyncGenerator.next r g v cap) h₁ (.ok ()) :=
  .step (.read present) (.step .resolve done)

theorem throw_before_start (present : h.objects g = some (cell c .suspendedStart []))
    (rejected : Runs δ ((h.storeFrame g none).set g (cell c .completed []))
      (completeGeneratorRequest r cap (.error error) true none) h₁ (.ok ())) :
    Runs δ h (Runtime.AsyncGenerator.throwValue r g error cap) h₁ (.ok ()) :=
  .step (.read present) (.step .resolve (.step .discardGenerator
    (.step (.read present) (.step .resolve (.step (.write present) rejected)))))

theorem return_before_start (present : h.objects g = some (cell c .suspendedStart []))
    (waiting : Runs δ
      (((h.set g (cell c .suspendedStart [⟨.returnValue,v,cap⟩])).storeFrame g none).set g
        (draining c [⟨.returnValue,v,cap⟩]))
      (asyncGeneratorAwaitReturn r g) h₁ (.ok ())) :
    Runs δ h (Runtime.AsyncGenerator.returnValue r g v cap) h₁ (.ok ()) :=
  .step (.read present) (.step .resolve (.step (.write present)
    (.step (.read (Heap.get_set ..)) (.step .resolve (.step .discardGenerator
      (.step (.read (Heap.get_set ..)) (.step .resolve (.step (.write (Heap.get_set ..)) waiting))))))))

theorem empty_queue (present : h.objects g = some (draining c [])) :
    Runs δ h (asyncGeneratorDrainQueue r g) (h.set g (cell c .completed [])) (.ok ()) :=
  .loop (.stop (.step (.read present) (.step .resolve (.step (.read present)
    (.step .resolve (.step (.write present) .done)))))) .done

theorem settles_fifo (items extra : List GeneratorRequest) (other : PromiseCapability)
    (first : h.objects g = some (draining c (⟨.next,v,cap⟩ :: ⟨.throwValue,error,other⟩ :: items)))
    (resolved : Runs δ h (asyncGeneratorCompleteStep r g (.ok .undefined) true) h₁ (.ok ()))
    (second : h₁.objects g = some (draining c (⟨.throwValue,error,other⟩ :: (items ++ extra))))
    (rejected : Runs δ h₁ (asyncGeneratorCompleteStep r g (.error error) true) h₂ (.ok ()))
    (rest : Repeats δ h₂ .drain (Runtime.AsyncGenerator.queueStep r g) h₃ (.ok ())) :
    Runs δ h (asyncGeneratorDrainQueue r g) h₃ (.ok ()) := by
  refine .loop ?_ .done
  refine .more (next := .drain) (h' := h₁) (.step (.read first) (.step .resolve ?_)) ?_
  · apply Runs.bind_normal resolved
    exact .done
  refine .more (.step (.read second) (.step .resolve ?_)) rest
  apply Runs.bind_normal rejected
  exact .done

theorem return_waits_for_promise (tail : List GeneratorRequest) (promise yes no : ObjectId)
    (live : h.objects g = some (draining c (⟨.returnValue,v,cap⟩ :: tail)))
    (resolved : Runs δ h (promiseResolve r r.promiseConstructor v) h₁ (.ok promise))
    (onYes : Runs δ h₁ (createBuiltinFunction r (.generatorAwaitReturn g false) 1
      (.str JSString.empty)) h₂ (.ok yes))
    (onNo : Runs δ h₂ (createBuiltinFunction r (.generatorAwaitReturn g true) 1
      (.str JSString.empty)) h₃ (.ok no))
    (attached : Runs δ h₃ (performPromiseThen r promise (.object yes) (.object no)) h₄
      (.ok .undefined)) :
    Runs δ h (asyncGeneratorDrainQueue r g) h₄ (.ok ()) := by
  refine .loop (.more (.step (.read live) (.step .resolve .done))
      (.stop (.step (.read live) (.step .resolve ?_)))) .done
  apply Runs.bind_normal resolved.capture
  apply Runs.bind_normal onYes
  apply Runs.bind_normal onNo
  apply Runs.bind_normal attached
  exact .done

theorem synchronous_promise_failure
    (live : h.objects g = some (draining c [⟨.returnValue,v,cap⟩]))
    (failed : Runs δ h (promiseResolve r r.promiseConstructor v) h₁ (.error (.thrown error)))
    (rejected : Runs δ h₁ (asyncGeneratorCompleteStep r g (.error error) true) h₂ (.ok ()))
    (empty : h₂.objects g = some (draining c [])) :
    Runs δ h (asyncGeneratorAwaitReturn r g) (h₂.set g (cell c .completed [])) (.ok ()) := by
  refine .loop ?_ .done
  refine .more (next := .drain) (h' := h₂) (.step (.read live) (.step .resolve ?_)) ?_
  · apply Runs.bind_normal failed.capture
    apply Runs.bind_normal rejected
    exact .done
  exact .stop (.step (.read empty) (.step .resolve (.step (.read empty)
    (.step .resolve (.step (.write empty) .done)))))

theorem reaction_resumes_drain (reject : Bool) (q : List GeneratorRequest)
    (live : h.objects g = some (draining c (⟨.returnValue,v,cap⟩ :: q)))
    (settled : Runs δ h
      (asyncGeneratorCompleteStep r g (if reject then .error error else .ok error) true) h₁ (.ok ()))
    (rest : Runs δ h₁ (asyncGeneratorDrainQueue r g) h₂ (.ok ())) :
    Runs δ h (generatorAwaitReturnReaction r g reject error) h₂ (.ok .undefined) := by
  refine .step (.read live) (.step .resolve ?_)
  apply Runs.bind_normal settled
  apply Runs.bind_normal rest
  exact .done

theorem completed_body (result : Completion) (outcome : Except Value Value)
    (resultCase : (∃ x, result = .normal x ∧ outcome = .ok .undefined) ∨
                  (∃ x, result = .returnValue x ∧ outcome = .ok x) ∨
                  (∃ x, result = .throw x ∧ outcome = .error x))
    (input : Outcome Value) (q : List GeneratorRequest)
    (driven : Executes δ h (.driveGenerator g input) h₁ (.ok (.finish result)))
    (live : h₁.objects g = some (cell c .executing q))
    (done : Runs δ (h₁.set g (draining c q))
      (asyncGeneratorCompleteStep r g outcome true) h₂ (.ok ()))
    (rest : Runs δ h₂ (asyncGeneratorDrainQueue r g) h₃ (.ok ())) :
    Runs δ h (driveAsyncGenerator r g input) h₃ (.ok ()) := by
  refine .step driven (.step (.read live) (.step .resolve (.step (.write live) ?_)))
  rcases resultCase with ⟨x,rfl,rfl⟩ | ⟨x,rfl,rfl⟩ | ⟨x,rfl,rfl⟩ <;>
    apply Runs.bind_normal done <;> exact rest

theorem next_starts_once (present : h.objects g = some (cell c .suspendedStart []))
    (drive : Runs δ ((h.set g (cell c .suspendedStart [⟨.next,v,cap⟩])).set g
      (cell c .executing [⟨.next,v,cap⟩])) (driveAsyncGenerator r g (.ok v)) h₁ (.ok ())) :
    Runs δ h (Runtime.AsyncGenerator.next r g v cap) h₁ (.ok ()) :=
  .step (.read present) (.step .resolve (.step (.read present) (.step .resolve
    (.step (.write present) (.step (.read (Heap.get_set ..)) (.step .resolve
      (.step (.read (Heap.get_set ..)) (.step .resolve (.step (.write (Heap.get_set ..)) drive)))))))))

theorem resume_yield (method : GeneratorMethod)
    (present : h.objects g = some (cell c .suspendedYield []))
    (drive : Runs δ ((h.set g (cell c .suspendedYield [⟨method,v,cap⟩])).set g
      (cell c .executing [⟨method,v,cap⟩])) (driveAsyncGenerator r g (method.input v)) h₁ (.ok ()))
    (created : Runs δ h₂ (newIntrinsicCapability r) h (.ok cap)) :
    Runs δ h₂ (asyncGeneratorMethod r method (.object g) v) h₁ (.ok (.object cap.promise)) := by
  apply Runs.bind_normal created
  refine .step (.read present) ?_
  cases method with
  | next | throwValue =>
    refine .step (.read present) (.step .resolve (.step (.read present) (.step .resolve
      (.step (.write present) (.step (.read (Heap.get_set ..)) (.step .resolve
        (.step (.read (Heap.get_set ..)) (.step .resolve (.step (.write (Heap.get_set ..)) ?_)))))))))
    apply Runs.bind_normal drive
    exact .done
  | returnValue =>
    refine .step (.read present) (.step .resolve (.step (.write present)
      (.step (.read (Heap.get_set ..)) (.step .resolve
        (.step (.read (Heap.get_set ..)) (.step .resolve
          (.step (.read (Heap.get_set ..)) (.step .resolve (.step (.write (Heap.get_set ..)) ?_)))))))))
    apply Runs.bind_normal drive
    exact .done

def claimed (base : Heap) (i : Nat) :=
  {base with generatorAwaits := fun j => if j = i then none else base.generatorAwaits j}

/-- The actual drive command records the continuation, restores the caller
and identifies the generator owning the Await reaction. -/
theorem pause_await (i : Nat) (input : Outcome Value)
    (k : Outcome Value → Program Completion)
    (live : h.generators g = some ⟨ctx,fun _ => .step (.suspendAt i) k⟩) :
    Runs δ h (driveAsyncGenerator r g input)
      ((h.beginGenerator g ctx).pauseGenerator g h.contexts ⟨ctx,k⟩ (.awaitAt i)) (.ok ()) :=
  .step (.generatorPause live .here rfl) .done

theorem pause_yield (input : Outcome Value) (k : Outcome Value → Program Completion)
    (live : h.generators g = some ⟨ctx,fun _ => .step (.yieldValue v) k⟩) :
    Runs δ h (driveAsyncGenerator r g input)
      ((h.beginGenerator g ctx).pauseGenerator g h.contexts ⟨ctx,k⟩ (.yielding v)) (.ok ()) :=
  .step (.generatorPause live .yielded rfl) .done

theorem claimed_generator (i : Nat) (reject : Bool) (owner : h.generatorAwaits i = some g)
    (drive : Runs δ (claimed h i)
      (driveAsyncGenerator r g (if reject then .error (.thrown v) else .ok v)) h₁ (.ok ())) :
    Runs δ h (resumeReaction r i reject v) h₁ (.ok .undefined) := by
  refine .step .claimGeneratorAwait ?_
  simp only [owner]
  apply Runs.bind_normal drive
  exact .done

theorem ordinary_await (i : Nat) (reject : Bool) (ordinary : h.generatorAwaits i = none)
    (resume : Runs δ (claimed h i) (resumeAwait i reject v) h₁ (.ok .undefined)) :
    Runs δ h (resumeReaction r i reject v) h₁ (.ok .undefined) := by
  refine .step .claimGeneratorAwait ?_
  simp only [ordinary]
  exact resume

/-- A rejected return reaction removes the request before invoking its
reject function. Drain reads the changed queue and closes it. -/
theorem rejected_return_finishes
    (live : h.objects g = some (draining c [⟨.returnValue,v,cap⟩]))
    (reject : Runs δ (h.set g (draining c [])) (call (.object cap.reject) .undefined [error])
      h₁ (.ok .undefined))
    (empty : h₁.objects g = some (draining c [])) :
    Runs δ h (generatorAwaitReturnReaction r g true error) (h₁.set g (cell c .completed []))
      (.ok .undefined) := by
  refine .step (.read live) (.step .resolve ?_)
  apply Runs.bind_normal (a := ()) (h' := h₁)
  · refine .step (.read live) (.step .resolve (.step .resolve
      (.step (.read live) (.step .resolve (.step (.write live) ?_)))))
    apply Runs.bind_normal reject
    exact .done
  apply Runs.bind_normal (empty_queue (δ := δ) (r := r) empty)
  exact .done

/-- The generator's own throwing code runs with its frame active. The
pending request is rejected after restoring the caller's context. -/
theorem throw_on_drive (input : Outcome Value)
    (live : h.objects g = some (cell c .executing [⟨.next,v,cap⟩]))
    (saved : h.generators g = some ⟨ctx,fun _ => .done (.throw error)⟩)
    (reject : Runs δ
      (((h.storeFrame g none).set g (draining c [⟨.next,v,cap⟩])).set g (draining c []))
      (call (.object cap.reject) .undefined [error]) h₁ (.ok .undefined))
    (empty : h₁.objects g = some (draining c [])) :
    Runs δ h (driveAsyncGenerator r g input) (h₁.set g (cell c .completed [])) (.ok ()) := by
  refine .step (.generatorFinish saved .done)
    (.step (.read live) (.step .resolve (.step (.write live) ?_)))
  apply Runs.bind_normal (p := asyncGeneratorCompleteStep r g (.error error) true) (a := ()) (h' := h₁)
  · refine .step (.read (Heap.get_set ..)) (.step .resolve (.step .resolve
      (.step (.read (Heap.get_set ..)) (.step .resolve (.step (.write (Heap.get_set ..)) ?_)))))
    apply Runs.bind_normal reject
    exact .done
  exact empty_queue empty

end Checks.AsyncGenerator
