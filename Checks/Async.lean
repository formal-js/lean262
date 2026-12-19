import Ecma262.Runtime.ArrayAsync

namespace Checks.Async
open Ecma262 Ecma262.Runtime

variable {δ : Dispatch} {h h' : Heap} {r : Realm} {cap : PromiseCapability}

theorem no_job_during_evaluation (active : h.contexts ≠ []) :
    ¬ RunPromiseJob δ owner r h job h' := fun step => active step.oldest.1

theorem fifo (queue : h.promiseJobs = first :: rest) (step : RunPromiseJob δ owner r h job h') :
    job = first := by
  have he := step.oldest.2.1
  rw [queue] at he
  exact (Option.some.inj he).symm

theorem handlerless_fulfill (r : Realm) (arg : Value)
    (present : h.objects cap.resolve = some f) (callable : f.callable)
    (call : Executes δ h (.invoke cap.resolve (.call .undefined [arg])) h' (.ok answer)) :
    Runs δ h (runReaction r ⟨some cap,false,none⟩ arg) h' (.ok (some answer)) := by
  refine .step (.read present) ?_
  simp only [Program.bind,callable]
  exact .step call .done

theorem handlerless_reject (r : Realm) (reason : Value)
    (present : h.objects cap.reject = some f) (callable : f.callable)
    (call : Executes δ h (.invoke cap.reject (.call .undefined [reason])) h' (.ok answer)) :
    Runs δ h (runReaction r ⟨some cap,true,none⟩ reason) h' (.ok (some answer)) := by
  refine .step (.read present) ?_
  simp only [Program.bind,callable]
  exact .step call .done

theorem no_mapper_no_extra_await (r : Realm) (v recv : Value) (k : Nat) :
    asyncMapper r .undefined recv v k = .done v := rfl

theorem invalid_mapper_first (r : Realm) (ctor items recv : Value) :
    arrayFromAsync r ctor items .null recv = .raise .typeError := rfl

/-- The loop has already advanced one iteration when the Await suspends.
Its continuation handles both a returned value and a thrown reason. -/
def resumed : Outcome Value → Program (Bool ⊕ Completion)
  | .ok v => .done (.inr (.returnValue v))
  | .error (.thrown e) => .done (.inr (.throw e))
  | .error e => .fail e

def iterations (i : Nat) : Bool → Program (Bool ⊕ Completion)
  | false => .done (.inl true)
  | true => .step (.suspendAt i) resumed

def suspended (ctx : ExecutionContext) (cap : PromiseCapability) (i : Nat) : AsyncSuspension :=
  ⟨ctx,cap,fun value => resumeLoop (resumed value) (iterations i) Program.endWith⟩

theorem loop_suspends (ctx : ExecutionContext) (cap : PromiseCapability)
    (free : h.suspensions i = none) :
    Runs δ h (asyncBlockStart ctx cap (Program.repeatFrom false (iterations i)))
      {h with suspensions := fun j => if j = i then some (suspended ctx cap i) else h.suspensions j}
      (.ok ()) := by
  refine .startAsync (.wait (h' := {h with contexts := ctx :: h.contexts}) ?_ rfl free) .done
  exact .nextIteration (state' := true) .done (.inLoop .here)

def remove (h : Heap) (i : Nat) : Heap :=
  {h with suspensions := fun j => if j = i then none else h.suspensions j}

theorem rejected_resumption (found : h.suspensions i = some (suspended ctx cap i))
    (reject : Executes δ (remove h i) (.invoke cap.reject (.call .undefined [reason])) h' (.ok result)) :
    Runs δ h (resumeAwait i true reason) h' (.ok .undefined) := by
  exact .step (.resumeAsync found (.finish (result := .throw reason) .done (.step reject .done))) .done

theorem fulfilled_resumption (found : h.suspensions i = some (suspended ctx cap i))
    (resolve : Executes δ (remove h i) (.invoke cap.resolve (.call .undefined [value])) h' (.ok result)) :
    Runs δ h (resumeAwait i false value) h' (.ok .undefined) := by
  exact .step (.resumeAsync found (.finish (result := .returnValue value) .done (.step resolve .done))) .done

end Checks.Async
