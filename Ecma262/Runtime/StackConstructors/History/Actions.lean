module

public import Ecma262.Runtime.StackConstructors.History.Async

@[expose] public section

namespace Ecma262.Runtime.StackConstructors.History
open ReferenceRecords

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {δ : Dispatch} {r : Realm} {h mid final : Heap} {o fn : ObjectId}
  {mode b : Bool} {c : Cell} {s : DisposableSlots} {args : List Value} {waiter : Option AwaitOp}
  {events : List DisposableMethod} {resource : DisposableResource} {v : Value}

theorem Trace.same_store (same : h.objects = final.objects) :
    Trace δ mode o h final [] :=
  .ambient (.frames same) (by simp only [slots,same])

theorem Trace.appended (chain : Append mode resource owner h final out) :
    Trace δ mode o h final [] := by
  apply Trace.append (owner := owner) (resource := resource) (out := out)
  change run δ _ _ _ _
  rw [run_append]
  exact chain

/-- The execution of use splits at the possibly effectful acquisition.
In particular, a getter can close the stack before throwing. Its
history is retained even when registration fails. -/
theorem use_resource (action : Runs δ h (useResource r mode o v) final out) :
    ∃ mid result, Runs δ h (disposableResource r v (disposableKind r mode) none) mid result ∧
      Trace δ mode o mid final [] ∧
      ((result = .ok none ∧ final = mid ∧ out = .ok v) ∨
       (∃ res, result = .ok (some res) ∧ Append mode res o mid final (.ok ()) ∧ out = .ok v) ∨
       (∃ err, result = .error err ∧ final = mid ∧ out = .error err)) := by
  change run δ _ _ _ _ at action
  rw [run_use,←DeclarationAudit.run_acquire] at action
  rcases action with ⟨mid,res,got,post⟩|⟨err,got,rfl⟩
  · rcases post with ⟨after,_,changeList,rfl,rfl⟩|⟨err,failed,_⟩
    · cases res with
      | none =>
        obtain ⟨rfl,_⟩ := changeList
        exact ⟨_,_,got,.nil,.inl ⟨rfl,rfl,rfl⟩⟩
      | some res =>
        exact ⟨_,_,got,.appended changeList,.inr (.inl ⟨res,rfl,changeList,rfl⟩)⟩
    · cases res with
      | none => cases failed.2
      | some res =>
        change Append mode res o mid final (.error err) at failed
        generalize proof : Except.error err = answer at failed
        clear got
        exfalso
        induction failed with
        | here => contradiction
        | moved _ _ _ _ ih => exact ih proof
  · exact ⟨_,_,got,.nil,.inr (.inr ⟨err,rfl,rfl,rfl⟩)⟩

theorem registered (action : Runs δ h (deferResource r mode o (.object fn)) final out)
    (found : h.objects fn = some c) : Trace δ mode o h final [] := by
  rw [run_defer found] at action
  split at action
  · rcases action with ⟨_,_,app,rfl,_⟩|⟨_,app,_⟩ <;> exact .appended app
  · rw [action.1]; exact .nil

theorem adopt (action : Runs δ h (adoptResource r mode o v (.object fn)) final out)
    (found : h.objects fn = some c) (callable : c.callable = true) :
    ∃ mid answer, Runs δ h (createBuiltinFunction r (.disposeAdopt fn v) 0 (.str JSString.empty))
      mid answer ∧ Trace δ mode o mid final [] := by
  rw [run_adopt found,ite_eq_left callable] at action
  rcases action with ⟨mid,closure,created,post⟩|⟨_,failed,_⟩
  · rcases post with ⟨_,_,app,rfl,_⟩|⟨_,app,_⟩ <;> exact ⟨_,_,created,.appended app⟩
  · exact ⟨_,_,failed,.nil⟩

/-- A completed or throwing intrinsic call. Reentrant callbacks are
accounted for only in the continuation, which starts after marking. -/
theorem dispose_run (found : h.objects o = some c) (brand : c.stackSlots mode = some s)
    (action : Runs δ h (disposableMethod r mode .dispose (.object o) args waiter) final out) :
    ∃ mid pending, Trace δ mode o h mid [.dispose] ∧ state mode o mid = some true ∧
      Runs δ mid (continueDispose r waiter pending) final out := by
  obtain ⟨mid,work,begin,tail⟩ := (invocation found brand).mp action
  exact ⟨mid,work,.dispose begin,after_begin (observe found brand) begin,tail⟩

/-- Both branches of AsyncRun. The captured heap in the second branch
is before saving the continuation. The first branch restores the
outer context and invokes the actual capability settlement function. -/
inductive Tail (δ : Dispatch) (r : Realm) (cap : PromiseCapability)
    (stack : ContextStack) (pending : Option (List DisposableResource)) : Heap → Heap → Prop
  | finish {h mid final : Heap} {v : Value} (completed : Runs δ h (afterEntry r (.ok pending)) mid (.ok result))
      (settled : Runs δ {mid with contexts := stack} (asyncSettlement cap result) final (.ok v)) :
      Tail δ r cap stack pending h final
  | wait {h mid : Heap} (paused : Suspends δ h (afterEntry r (.ok pending)) mid (.awaitAt i) next)
      (top : mid.contexts = ctx :: stack) (fresh : mid.suspensions i = none) :
      Tail δ r cap stack pending h (Async.save mid stack i ctx cap next)

/-- Extract the closing event from the actual AsyncRun, before either
the first suspension or the settlement of the capability. -/
theorem async_body (found : h.objects o = some c) (brand : c.stackSlots true = some s)
    (run : AsyncRun δ h ctx cap (Async.task r (.object o)) final) :
    ∃ mid pending, Trace δ true o h mid [.dispose] ∧ state true o mid = some true ∧
      Tail δ r cap h.contexts pending mid final := by
  let inside := {h with contexts := ctx :: h.contexts}
  have enter : Trace δ true o h inside [] := .same_store rfl
  have source : inside.objects o = some c := found
  cases run with
  | finish done settled =>
    obtain ⟨mid,pending,begin,post⟩ := task_runs source brand done
    exact ⟨mid,pending,enter.thenDo (.dispose begin),after_begin (observe source brand) begin,
      .finish post settled⟩
  | wait paused top fresh =>
    obtain ⟨mid,begin,_,_,post⟩ := task_waits source brand paused
    exact ⟨mid,_,enter.thenDo (.dispose begin),after_begin (observe source brand) begin,
      .wait post top fresh⟩

end Ecma262.Runtime.StackConstructors.History
