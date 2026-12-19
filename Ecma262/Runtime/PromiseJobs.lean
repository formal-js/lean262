module

public import Ecma262.Runtime.PromiseMethods

@[expose] public section

namespace Ecma262.Runtime

def runReaction (r : Realm) (reaction : PromiseReaction) (arg : Value) :
    Program (Option Value) := do
  let result ← match reaction.handler with
    | none => pure (if reaction.reject then Except.error (.thrown arg) else .ok arg)
    | some cb => (hostCallJobCallback r.browser cb .undefined [arg]).capture
  match reaction.capability,result with
  | none,.ok _ => return none
  | none,.error _ => required none
  | some cap,.error e => return some (← call (.object cap.reject) .undefined [← thrownValue r e])
  | some cap,.ok v => return some (← call (.object cap.resolve) .undefined [v])

def runThenable (r : Realm) (promise thenable : ObjectId) (cb : JobCallback) :
    Program Value := do
  let (resolve,reject) ← createResolvingFunctions r promise
  let out ← (hostCallJobCallback r.browser cb (.object thenable) [.object resolve,.object reject]).capture
  match out with
  | .ok v => return v
  | .error e => call (.object reject) .undefined [← thrownValue r e]

def runPromiseJob (current : Realm) : PromiseJob → Program (Option Value)
  | .reaction reaction v => runReaction current reaction v
  | .thenable promise thenable cb => some <$> runThenable current promise thenable cb

/-- When the job has a realm, the host must arrange a running context and
the active script or module from enqueue time. The top realm is host-chosen.
For a null realm, the host may leave the stack empty. -/
def PreparedForJob (owner : ScriptOrModule → Realm) (job : ScheduledPromiseJob)
    (stack : ContextStack) : Prop :=
  job.realm.isSome = true →
    stack ≠ [] ∧ getActiveScriptOrModule stack = job.origin ∧
    ∀ s, job.origin = some s → ∃ ctx, stack.find? (·.origin.isSome) = some ctx ∧
      ctx.realm = owner s

/-- A step removes exactly the oldest pending Promise job. Preparation and
cleanup delimit a run to completion. The initial realm parameter is used
only when the host selects an empty stack. -/
inductive RunPromiseJob (δ : Dispatch) (owner : ScriptOrModule → Realm) (initial : Realm) :
    Heap → ScheduledPromiseJob → Heap → Prop where
  | run (idle : h.contexts = []) (oldest : h.promiseJobs = job :: rest)
      (prep : PreparedForJob owner job stack)
      (execute : Runs δ {h with contexts := stack, promiseJobs := rest}
        (runPromiseJob ((stack.head?.map ExecutionContext.realm).getD initial) job.job)
        h' (.ok result)) :
      RunPromiseJob δ owner initial h job {h' with contexts := []}

theorem RunPromiseJob.oldest {δ owner initial h job h'}
    (step : RunPromiseJob δ owner initial h job h') :
    h.contexts = [] ∧ h.promiseJobs.head? = some job ∧ h'.contexts = [] := by
  cases step with
  | run idle first _ _ => exact ⟨idle, by rw [first]; rfl, rfl⟩

end Ecma262.Runtime
