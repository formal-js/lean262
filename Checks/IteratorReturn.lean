import Ecma262.Runtime.AsyncIterator
import Ecma262.Runtime.Destructuring

namespace Checks.IteratorReturn
open Ecma262 Ecma262.Runtime Ecma262.Runtime.Destructuring
set_option maxRecDepth 8192

variable (r : Realm) {δ : Dispatch} {h h₁ h₂ h₃ h₄ : Heap}
  {method next obj result : ObjectId}

def callable : Cell := {base := Ordinary.create none, callable := true}

theorem close_on_return_non_object (v answer : Value) (primitive : answer.kind ≠ .object) :
    IteratorRecord.closeDecision (α := Unit) (.error (.returned v)) (.ok (some answer)) =
      .error (.fault .typeError) := by
  cases answer <;> simp_all [Value.kind,IteratorRecord.closeDecision]

theorem no_method_preserves_return (it : IteratorRecord) (v : Value) (waitFor : AwaitOp)
    (lookup : Executes δ h (.invoke it.iterator (.get (key "return") (.object it.iterator)))
      h₁ (.ok .undefined)) :
    Runs δ h (asyncIteratorClose it r (α := Unit) (.error (.returned v)) waitFor)
      h₁ (.error (.returned v)) :=
  .step lookup .done

theorem sync_valid_result (it : IteratorRecord) (v : Value)
    (lookup : Executes δ h (.invoke it.iterator (.get (key "return") (.object it.iterator)))
      h₁ (.ok (.object method)))
    (ok : h₁.objects method = some callable)
    (answer : Executes δ h₁ (.invoke method (.call (.object it.iterator) []))
      h₂ (.ok (.object result))) :
    Runs δ h (it.onAbrupt r (α := Unit) (.fail (.returned v))) h₂ (.error (.returned v)) :=
  .step lookup (.step (.read ok) (.step (.read ok) (.step answer .done)))

theorem async_rejection_over_return (it : IteratorRecord) (waitFor : AwaitOp)
    (v reason promise : Value)
    (lookup : Executes δ h (.invoke it.iterator (.get (key "return") (.object it.iterator)))
      h₁ (.ok (.object method)))
    (ok : h₁.objects method = some callable)
    (answer : Executes δ h₁ (.invoke method (.call (.object it.iterator) [])) h₂ (.ok promise))
    (awaited : Runs δ h₂ (waitFor promise) h₃ (.error (.thrown reason))) :
    Runs δ h (ifAbruptCloseAsyncIterator it r (α := Unit) (.fail (.returned v)) waitFor)
      h₃ (.error (.thrown reason)) := by
  have close : Runs δ h (do
      let some f ← getMethod r (.object it.iterator) (key "return") | return none
      let value ← call (.object f) (.object it.iterator)
      return some (← waitFor value)) h₃ (.error (.thrown reason)) := by
    refine .step lookup (.step (.read ok) (.step (.read ok) (.step answer ?_)))
    apply Runs.bind_abrupt awaited
  exact Runs.bind_normal (k := fun inner => Program.endWith
    (IteratorRecord.closeDecision (.error (.returned v)) inner)) close.capture .done

/-- Once the inner close replaces the pending return with a throw, the
outer close still runs, and its own failure cannot displace that throw. -/
theorem two_close_errors (outer inner : IteratorRecord) (v first second : Value)
    (a : Executes δ h (.invoke inner.iterator (.get (key "return") (.object inner.iterator)))
      h₁ (.error (.thrown first)))
    (b : Executes δ h₁ (.invoke outer.iterator (.get (key "return") (.object outer.iterator)))
      h₂ (.error (.thrown second))) :
    Runs δ h (ifAbruptCloseIterators r [outer,inner] (α := Unit) (.fail (.returned v)))
      h₂ (.error (.thrown first)) :=
  .step a (.step b .done)

theorem destructuring_target_return (v err : Value)
    (closed : Executes δ h (.invoke obj (.get (key "return") (.object obj)))
      h₁ (.error (.thrown err))) :
    let it : IteratorRecord := ⟨obj,.object next,false⟩
    let target := PatternTarget.expression (.fail (.returned v)) none
    Runs δ h (do
      let answer ← iteratorElement r false none it ⟨target,none⟩
      finishIterator r answer) h₁ (.error (.thrown err)) := by
  intro it target
  exact .step closed .done

/-- Resume a single suspended assignment target in the two abrupt ways.
The lookup runs in both cases, with different observable precedence. -/
theorem resumed_destructuring_target (yielded : ObjectId) (v err : Value)
    (closed : Executes δ h (.invoke obj (.get (key "return") (.object obj)))
      h₁ (.error (.thrown err))) :
    let it : IteratorRecord := ⟨obj,.object next,false⟩
    let target := PatternTarget.expression
      (do return .value (← Program.issue (.yieldValue (.object yielded)))) none
    ∃ resume, Suspends δ h (do
      let answer ← iteratorElement r false none it ⟨target,none⟩
      finishIterator r answer) h (.yielding (.object yielded)) resume ∧
      Runs δ h (resume (.error (.returned v))) h₁ (.error (.thrown err)) ∧
      Runs δ h (resume (.error (.thrown v))) h₁ (.error (.thrown v)) := by
  intro it target
  refine ⟨_, .yielded, ?_, ?_⟩
  · exact .step closed .done
  · exact .step closed .done

theorem exhausted_initializer_return (it : IteratorRecord) (v : Value) (p : AssignmentPatternCode) :
    let e : PatternElement := ⟨.assignment p,some (.expression (.fail (.returned v)))⟩
    (do
      let answer ← iteratorElement r false none it.finish e
      finishIterator r answer) = Program.fail (.returned v) := rfl

theorem for_await_closing_error (it : IteratorRecord) (ops : AsyncIteration) (v err : Value)
    (closed : Executes δ h (.invoke it.iterator (.get (key "return") (.object it.iterator)))
      h₁ (.error (.thrown err))) :
    Runs δ h (closeAfterLoop r it (.asyncIterate ops) (.returnValue v)) h₁ (.ok (.throw err)) :=
  .step closed .done

theorem for_await_preserves_throw (it : IteratorRecord) (ops : AsyncIteration) (v err : Value)
    (closed : Executes δ h (.invoke it.iterator (.get (key "return") (.object it.iterator)))
      h₁ (.error (.thrown err))) :
    Runs δ h (closeAfterLoop r it (.asyncIterate ops) (.throw v)) h₁ (.ok (.throw v)) :=
  .step closed .done

section Loop
variable (v : Value) (labels : List JSString) (ctx : ExecutionContext) (stack : ContextStack)
  (active : h.contexts = ctx :: stack)
  (live : h.objects next = some callable)
  (invokeNext : Executes δ h (.invoke next (.call (.object obj) [])) h₁ (.ok (.object result)))
  (more : Executes δ h₁ (.invoke result (.get (key "done") (.object result)))
    h₂ (.ok (.boolean false)))
  (item : Executes δ h₂ (.invoke result (.get (key "value") (.object result))) h₃ (.ok .null))

include active live invokeNext more item

theorem for_of_closes_on_binding_return (err : Value) (body : Statement)
    (closed : Executes δ h₃ (.invoke obj (.get (key "return") (.object obj)))
      h₄ (.error (.thrown err))) :
    Runs δ h (forInOfBody r (.pattern fun _ => .fail (.returned v)) body
      ⟨obj,.object next,false⟩ .iterate labels none) h₄ (.ok (.throw err)) := by
  refine .step .contexts ?_
  simp only [Program.bind,active]
  refine .step .resolve (.loop (h' := h₄) (response := .ok (.throw err)) (.stop ?_) .done)
  exact .step (.read live) (.step invokeNext (.step more (.step item (.step closed .done))))

set_option maxHeartbeats 1000000 in
theorem for_of_resumes_in_body (yielded : ObjectId) (err : Value)
    (closed : Executes δ h₃ (.invoke obj (.get (key "return") (.object obj)))
      h₄ (.error (.thrown err))) :
    let body := expressionStatement r (do
      return .value (← Program.issue (.yieldValue (.object yielded))))
    ∃ resume, Suspends δ h (forInOfBody r (.pattern fun _ => .done ()) body
      ⟨obj,.object next,false⟩ .iterate labels none) h₃ (.yielding (.object yielded)) resume ∧
      Runs δ h₃ (resume (.error (.returned v))) h₄ (.ok (.throw err)) ∧
      Runs δ h₃ (resume (.error (.thrown v))) h₄ (.ok (.throw v)) := by
  intro body
  have frame : Executes δ h (.resolve h.contexts.head?) h (.ok ctx) := by
    rw [active]
    exact .resolve
  refine ⟨_, .step .contexts (.step frame (.inLoop (.step (.read live)
    (.step invokeNext (.step more (.step item .yielded)))))), ?_, ?_⟩
  · exact .step closed .done
  · exact .step closed .done

theorem for_in_skips_close_on_return :
    Runs δ h (forInOfBody r (.pattern fun _ => .done ()) (.fail (.returned v))
      ⟨obj,.object next,false⟩ .enumerate labels none) h₃ (.ok (.returnValue v)) := by
  refine .step .contexts ?_
  simp only [Program.bind,active]
  refine .step .resolve (.loop (h' := h₃) (response := .ok (.returnValue v)) (.stop ?_) .done)
  exact .step (.read live) (.step invokeNext (.step more (.step item .done)))

end Loop
end Checks.IteratorReturn
