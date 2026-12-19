import Ecma262.Runtime.StackConstructors

namespace Checks.StackConstructors
open Ecma262 Ecma262.Runtime Ecma262.Runtime.StackConstructors

set_option maxRecDepth 8192
set_option maxHeartbeats 750000

variable {δ : Dispatch} {r : Realm} {h mid last : Heap} {o first second error : ObjectId}
  {mode : Bool} {c a b : Cell} {waiter : Option AwaitOp} {primary suppressed : Value}

def two (mode : Bool) (first second : ObjectId) : DisposableSlots :=
  {resources := [callback mode first,callback mode second]}

def one (mode : Bool) (first : ObjectId) : DisposableSlots :=
  {resources := [callback mode first]}

/-- Registration order and disposal order on the same instance. The
second registration runs first. Both throw synchronously, so neither
a successful Await nor an assumption about scheduling is needed. -/
theorem deferred_errors (ordinary : RegExpInstances.OrdinaryMethods δ)
    (live : h.objects o = some c) (empty : c.stackSlots mode = some {})
    (aLive : h.objects first = some a) (aCall : a.callable = true)
    (bLive : h.objects second = some b) (bCall : b.callable = true)
    (late : Runs δ (mark
      (push (push h mode o c {} (callback mode first)) mode o
        (c.withStack mode (one mode first)) (one mode first) (callback mode second))
      mode o ((c.withStack mode (one mode first)).withStack mode (two mode first second))
      (two mode first second)) (call (.object second) .undefined) mid (.error (.thrown suppressed)))
    (early : Runs δ mid (call (.object first) .undefined) last (.error (.thrown primary)))
    (free : last.objects error = none) :
    let afterFirst := push h mode o c {} (callback mode first)
    let afterSecond := push afterFirst mode o (c.withStack mode (one mode first)) (one mode first)
      (callback mode second)
    Runs δ h (disposableMethod r mode .«defer» (.object o) [.object first])
      afterFirst (.ok .undefined) ∧
    Runs δ afterFirst (disposableMethod r mode .«defer» (.object o) [.object second])
      afterSecond (.ok .undefined) ∧
    Runs δ afterSecond (disposableMethod r mode .dispose (.object o) [] waiter)
      (combined r last error primary suppressed) (.error (.thrown (.object error))) := by
  intro afterFirst afterSecond
  let ca := c.withStack mode (one mode first)
  let cb := ca.withStack mode (two mode first second)
  have firstStack : afterFirst.objects o = some ca := Heap.get_set h o ca
  have secondStack : afterSecond.objects o = some cb := Heap.get_set afterFirst o cb
  have firstSlots : ca.stackSlots mode = some (one mode first) := by cases mode <;> rfl
  have secondSlots : cb.stackSlots mode = some (two mode first second) := by cases mode <;> rfl
  have keepCall : ∃ fn, afterFirst.objects second = some fn ∧ fn.callable = true := by
    by_cases same : second = o
    · subst second
      cases Option.some.inj (bLive.symm.trans live)
      exact ⟨ca,firstStack,by cases mode <;> exact bCall⟩
    · exact ⟨b,(Heap.get_other _ _ _ _ same).trans bLive,bCall⟩
  obtain ⟨fn,stillLive,stillCall⟩ := keepCall
  exact ⟨deferred live empty rfl rfl aLive aCall,
    deferred firstStack firstSlots rfl rfl stillLive stillCall,
    two_errors (first := first) (second := second) ordinary secondStack secondSlots rfl rfl late early free⟩

/-- Rejection of the newest resource resumes directly at the next
call. A normal result there suspends again with the original exception
still pending, so fulfillment cannot erase that first exception. -/
theorem reject_then_wait {xs : List DisposableResource} {value : Option ObjectId}
    {x : Value} {index : Nat}
    (call : Runs δ h (Runtime.call (.object first) ((value.map Value.object).getD .undefined))
      mid (.ok x))
    (ready : Runs δ mid (Interfaces.prepareAwait r x) last (.ok index)) :
    Suspends δ h (Async.finishTask r (Async.resume r (Async.resource value first :: xs)
      (false,true,Async.normal) (.error (.thrown suppressed)))) last (.awaitAt index)
      (fun result => Async.finishTask r (Async.resume r xs (false,true,.throw suppressed) result)) := by
  rw [Async.rejection]
  exact Async.suspend_next call ready

theorem rejected_brand (live : h.objects o = some (cell p mode)) (op : DisposableMethod) :
    Runs δ h (disposableMethod r (!mode) op (.object o) [] waiter) h (.error (.fault .typeError)) := by
  rw [StackConstructors.inspect live,(shape p mode).2.2.2.2]
  exact ⟨rfl,rfl⟩

/-- An invalid receiver of disposeAsync rejects the newly created promise.
Even the failing brand check takes place inside the async body. -/
theorem rejects_promise {ctx : ExecutionContext} {cap : PromiseCapability} {ret : Value}
    (capability : Runs δ h (newIntrinsicCapability r) mid (.ok cap))
    (active : mid.contexts.head? = some ctx)
    (found : mid.objects o = some c) (missing : c.stackSlots true = none)
    (free : mid.objects error = none)
    (reject : Runs δ (mid.set error (errorCell (r.errorProto (.native .typeError))))
      (invoke cap.reject (.call .undefined [.object error])) last (.ok ret)) :
    Runs δ h (action r true .dispose (.object o) []) last (.ok (.object cap.promise)) := by
  let inside := {mid with contexts := ctx :: mid.contexts}
  let result := inside.set error (errorCell (r.errorProto (.native .typeError)))
  have invalid : Runs δ inside (disposableMethod r true .dispose (.object o) [] (some (await r)))
      inside (.error (.fault .typeError)) := by
    rw [StackConstructors.inspect (h := inside) found,missing]
    exact ⟨rfl,rfl⟩
  refine Async.start capability active
    (.finish (h' := result) (result := .throw (.object error)) ?_ reject)
  unfold Async.task completed
  apply Runs.bind_normal (Runs.bind_abrupt invalid).capture
  exact .step (.alloc free) .done

/-- With one nullish async resource, there is no call. The final
Await of undefined still runs and saves a resumption. -/
theorem marker_wait {index : Nat}
    (prepared : Runs δ h (Interfaces.prepareAwait r .undefined) last (.ok index)) :
    Suspends δ h (disposeResources r [DeclarationAudit.marker] Async.normal (some (await r))) last
      (.awaitAt index) (fun answer => Program.bind (.endWith answer)
        (fun _ => Program.done Async.normal)) :=
  Interfaces.await_then prepared (fun _ => Program.done Async.normal)

end Checks.StackConstructors
