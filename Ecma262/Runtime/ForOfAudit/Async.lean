module

public import Ecma262.Runtime.ForOfAudit.Body

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ForOfAudit
open Interfaces (prepareAwait await_then await_capture_then consumeResult)

variable {δ : Dispatch} {r : Realm} {target : ForTarget} {stmt : Statement}
  {it : IteratorRecord} {labels : List JSString} {w : Option AwaitOp}
  {outer : Option EnvId} {h mid last final : Heap} {prior v : Value}
  {i : Nat} {ctx : ExecutionContext} {fn : ObjectId}

def asyncKind (r : Realm) := IterationKind.asyncIterate (asyncIterationOps r)

def resumeNext (r : Realm) (outer : Option EnvId) (target : ForTarget) (stmt : Statement)
    (it : IteratorRecord) (labels : List JSString) (w : Option AwaitOp) (prior : Value)
    (answer : Outcome Value) : Statement :=
  resumeLoop (Program.bind (.endWith answer) fun v => Program.bind (consumeResult r v)
    (process r outer target stmt it (asyncKind r) labels w prior))
    (iteration r outer target stmt it (asyncKind r) labels w) .endWith

theorem suspend_next (called : Runs δ h (call it.nextMethod (.object it.iterator)) mid (.ok v))
    (ready : Runs δ mid (prepareAwait r v) final (.ok i)) :
    Suspends δ h (Program.repeatFrom prior (iteration r outer target stmt it (asyncKind r) labels w))
      final (.awaitAt i) (resumeNext r outer target stmt it labels w prior) := by
  apply Suspends.inLoop
  let k := process r outer target stmt it (asyncKind r) labels w prior
  change Suspends δ h (Program.bind (Program.bind (call it.nextMethod (.object it.iterator))
    (fun x => Program.bind (await r x) (consumeResult r))) k) _ _ _
  rw [Program.bind_assoc]
  apply Ecma262.Runtime.Interfaces.after_normal called
  rw [Program.bind_assoc]
  exact await_then ready _

/-- The entire body evaluation, including the position to resume, goes
through the actual Await on the result of next. -/
theorem suspend_body (top : h.contexts.head? = some ctx)
    (called : Runs δ h (call it.nextMethod (.object it.iterator)) mid (.ok v))
    (ready : Runs δ mid (prepareAwait r v) final (.ok i)) :
    Suspends δ h (forInOfBody r target stmt it (asyncKind r) labels w)
      final (.awaitAt i) (resumeNext r ctx.lexical target stmt it labels w .undefined) := by
  have current : Runs δ h currentContext h (.ok ctx) := by
    apply Runs.step .contexts
    change Runs δ h (required h.contexts.head?) _ _
    rw [top]
    exact .step .resolve .done
  exact Ecma262.Runtime.Interfaces.after_normal (k := fun c => Program.repeatFrom Value.undefined
    (iteration r c.lexical target stmt it (asyncKind r) labels w)) current (suspend_next called ready)

theorem reject_next (reason : Value) :
    resumeNext r outer target stmt it labels w prior (.error (.thrown reason)) =
      .fail (.thrown reason) := rfl

theorem non_object_next (value : Value) (primitive : ∀ o, value ≠ .object o) :
    resumeNext r outer target stmt it labels w prior (.ok value) = .raise .typeError := by
  cases value <;> first | rfl | exact False.elim (primitive _ rfl)

theorem done_next (done : consume δ r v h final (.ok none)) :
    Runs δ h (resumeNext r outer target stmt it labels w prior (.ok v)) final
      (.ok (.normal (some prior))) := by
  rw [← run_consume] at done
  have stop := Runs.bind_normal
    (k := process r outer target stmt it (asyncKind r) labels w prior)
    (show Runs δ h (consumeResult r v) final (.ok none) from done)
    (show Runs δ final _ final (.ok (.inr (.normal (some prior)))) from .done)
  unfold resumeNext resumeLoop
  apply Runs.bind_normal stop.capture
  exact .done

private theorem capture_bind (p : Program α) (k : α → Program β) :
    (Program.bind p k).capture = Program.bind p.capture (fun
      | .ok v => (k v).capture
      | .error e => .done (.error e)) := by
  induction p with
  | endWith x => cases x <;> rfl
  | _ => simp only [Program.bind,Program.capture, *]

def finishClose (r : Realm) (pending : Completion) (result : Outcome (Option Value)) : Statement :=
  completed r (.endWith (IteratorRecord.closeDecision (encode pending) result))

theorem close_program (pending : Completion) :
    closeAfterLoop r it (asyncKind r) pending =
      Program.bind (inner r it (await r)).capture (finishClose r pending) := by
  have eq : closeAfterLoop r it (asyncKind r) pending =
      completed r (Program.bind (inner r it (await r)).capture (fun result =>
        .endWith (IteratorRecord.closeDecision (encode pending) result))) := by
    cases pending <;> rfl
  rw [eq]
  simp only [completed,Bind.bind,Ecma262.Runtime.Program.capture_bind,Program.bind_assoc]
  rfl

def resumeClose (r : Realm) (pending : Completion) : Outcome Value → Statement
  | .ok result => finishClose r pending (.ok (some result))
  | .error err => finishClose r pending (.error err)

private theorem suspend_inner
    (found : Runs δ h (getMethod r (.object it.iterator) (key "return")) mid (.ok (some fn)))
    (called : Runs δ mid (call (.object fn) (.object it.iterator)) last (.ok v))
    (ready : Runs δ last (prepareAwait r v) final (.ok i))
    (k : Outcome (Option Value) → Program α) :
    Suspends δ h (Program.bind (inner r it (await r)).capture k)
      final (.awaitAt i) (fun answer => k (answer.map some)) := by
  unfold inner
  simp only [Bind.bind]
  rw [capture_bind,Program.bind_assoc]
  apply Ecma262.Runtime.Interfaces.after_normal found.capture
  dsimp only
  rw [capture_bind,Program.bind_assoc]
  apply Ecma262.Runtime.Interfaces.after_normal called.capture
  dsimp only
  rw [capture_bind,Program.bind_assoc]
  refine Eq.mp ?_ (await_capture_then ready (fun answer => k (answer.map some)))
  congr 2
  funext answer
  cases answer <;> rfl

/-- AsyncIteratorClose suspends even if already unwinding a throw.
The saved continuation retains that throw until await finishes. -/
theorem suspend_close (pending : Completion)
    (found : Runs δ h (getMethod r (.object it.iterator) (key "return")) mid (.ok (some fn)))
    (called : Runs δ mid (call (.object fn) (.object it.iterator)) last (.ok v))
    (ready : Runs δ last (prepareAwait r v) final (.ok i)) (k : Completion → Program α) :
    Suspends δ h (Program.bind (closeAfterLoop r it (asyncKind r) pending) k)
      final (.awaitAt i) (fun answer => Program.bind (resumeClose r pending answer) k) := by
  rw [close_program,Program.bind_assoc]
  have paused := suspend_inner found called ready
    (fun result => Program.bind (finishClose r pending result) k)
  refine Eq.mp ?_ paused
  congr 1
  funext answer
  cases answer <;> rfl

theorem throw_saved (err : Value) (answer : Outcome Value) :
    resumeClose r (.throw err) answer = .done (.throw err) := by cases answer <;> rfl

theorem rejection_wins (pending : Completion) (noThrow : ∀ x, pending ≠ .throw x) (err : Value) :
    resumeClose r pending (.error (.thrown err)) = .done (.throw err) := by
  cases pending <;> first | rfl | exact False.elim (noThrow _ rfl)

theorem close_result (pending : Completion) (o : ObjectId) :
    resumeClose r pending (.ok (.object o)) = .done pending := by cases pending <;> rfl

theorem primitive_close (pending : Completion) (noThrow : ∀ x, pending ≠ .throw x)
    (value : Value) (primitive : ∀ o, value ≠ .object o) :
    resumeClose r pending (.ok value) = completed r (.raise .typeError) := by
  cases pending <;> cases value <;>
    first | rfl | exact False.elim (noThrow _ rfl) | exact False.elim (primitive _ rfl)

private theorem exit_continuation
    (found : Runs δ h (getMethod r (.object it.iterator) (key "return")) mid (.ok (some fn)))
    (called : Runs δ mid (call (.object fn) (.object it.iterator)) last (.ok v))
    (ready : Runs δ last (prepareAwait r v) final (.ok i))
    {k : Outcome (Option Value) → Program α} {resume : Outcome Value → Program α}
    (eq : ∀ answer, k (answer.map some) = resume answer) :
    Suspends δ h (Program.bind (inner r it (await r)).capture k) final (.awaitAt i) resume := by
  rw [← funext eq]
  exact suspend_inner found called ready k

def resumeExit (r : Realm) (outer : Option EnvId) (target : ForTarget) (stmt : Statement)
    (it : IteratorRecord) (labels : List JSString) (w : Option AwaitOp) (pending : Completion)
    (answer : Outcome Value) : Statement :=
  resumeLoop (Program.bind (resumeClose r pending answer) (fun c => .done (.inr c)))
    (iteration r outer target stmt it (asyncKind r) labels w) .endWith

/-- After a successful await of next, an exiting result suspends again
for the return method. The pending completion already contains any saved
iteration value, including a break that initially had an empty value. -/
theorem next_to_close {h₁ h₂ : Heap} {item : Value} {result : Completion}
    (got : consume δ r v h₁ h₂ (.ok (some item)))
    (ran : targetStep δ r outer target item stmt w h₂ h (.ok result))
    (no : ¬ LoopAudit.Advances labels result)
    (found : Runs δ h (getMethod r (.object it.iterator) (key "return")) mid (.ok (some fn)))
    (called : Runs δ mid (call (.object fn) (.object it.iterator)) last (.ok v'))
    (ready : Runs δ last (prepareAwait r v') final (.ok i)) :
    Suspends δ h₁ (resumeNext r outer target stmt it labels w prior (.ok v)) final (.awaitAt i)
      (resumeExit r outer target stmt it labels w (result.updateEmpty prior)) := by
  have neg := Bool.eq_false_iff.mpr (mt (LoopAudit.continues labels result).mp no)
  rw [← run_consume] at got
  rw [← run_target] at ran
  unfold ReferenceRecords.run at got ran
  change Suspends δ h₁ (resumeLoop (Program.bind (consumeResult r v)
    (process r outer target stmt it (asyncKind r) labels w prior))
    (iteration r outer target stmt it (asyncKind r) labels w) .endWith) _ _ _
  unfold resumeLoop
  simp only [Bind.bind]
  rw [capture_bind,Program.bind_assoc]
  apply Ecma262.Runtime.Interfaces.after_normal got.capture
  simp only [process,Bind.bind]
  rw [capture_bind,Program.bind_assoc]
  apply Ecma262.Runtime.Interfaces.after_normal ran.capture
  simp only [neg,Bool.false_eq_true,ite_false]
  rw [capture_bind,Program.bind_assoc,close_program,Ecma262.Runtime.Program.capture_bind,Program.bind_assoc]
  apply exit_continuation found called ready
  intro answer
  unfold resumeExit resumeLoop
  simp only [Bind.bind,capture_bind,Program.bind_assoc]
  cases answer <;> rfl

theorem resume_throw (reason : Value) (answer : Outcome Value) :
    resumeExit r outer target stmt it labels w (.throw reason) answer =
      .done (.throw reason) := by
  unfold resumeExit
  rw [throw_saved]
  rfl

theorem resume_rejected {pending : Completion} (noThrow : ∀ x, pending ≠ .throw x) (err : Value) :
    resumeExit r outer target stmt it labels w pending (.error (.thrown err)) =
      .done (.throw err) := by
  unfold resumeExit
  rw [rejection_wins pending noThrow]
  rfl

/-- Another iteration awaits a fresh next result, retaining the same
iterator and updating the accumulator exactly when a value is present. -/
theorem next_to_next {h₁ h₂ : Heap} {item : Value} {result : Completion}
    (got : consume δ r v h₁ h₂ (.ok (some item)))
    (ran : targetStep δ r outer target item stmt w h₂ h (.ok result))
    (yes : LoopAudit.Advances labels result)
    (called : Runs δ h (call it.nextMethod (.object it.iterator)) mid (.ok v'))
    (ready : Runs δ mid (prepareAwait r v') final (.ok i)) :
    Suspends δ h₁ (resumeNext r outer target stmt it labels w prior (.ok v)) final (.awaitAt i)
      (resumeNext r outer target stmt it labels w (result.value.getD prior)) := by
  have pos := (LoopAudit.continues labels result).mpr yes
  rw [← run_consume] at got
  rw [← run_target] at ran
  unfold ReferenceRecords.run at got ran
  change Suspends δ h₁ (resumeLoop (Program.bind (consumeResult r v)
    (process r outer target stmt it (asyncKind r) labels w prior))
    (iteration r outer target stmt it (asyncKind r) labels w) .endWith) _ _ _
  unfold resumeLoop
  simp only [Bind.bind]
  rw [capture_bind,Program.bind_assoc]
  apply Ecma262.Runtime.Interfaces.after_normal got.capture
  simp only [process,Bind.bind]
  rw [capture_bind,Program.bind_assoc]
  apply Ecma262.Runtime.Interfaces.after_normal ran.capture
  simp only [pos,ite_true]
  exact suspend_next called ready

theorem suspend_loop {expr : Evaluation} {h₀ : Heap}
    (opened : head δ r target.names expr (asyncKind r) h₀ h (.ok (some it)))
    (top : h.contexts.head? = some ctx)
    (called : Runs δ h (call it.nextMethod (.object it.iterator)) mid (.ok v))
    (ready : Runs δ mid (prepareAwait r v) final (.ok i)) :
    Suspends δ h₀ (forInOf r target expr stmt (asyncKind r) labels w) final (.awaitAt i)
      (resumeNext r ctx.lexical target stmt it labels (w <|> some (await r)) .undefined) := by
  rw [← run_head] at opened
  unfold forInOf
  apply Ecma262.Runtime.Interfaces.after_normal opened
  exact suspend_body top called ready

end Ecma262.Runtime.ForOfAudit
