module

public import Ecma262.Runtime.Runner.RecordJobs.Source
public import Ecma262.Runtime.Runner.Series.Unsettled

@[expose] public section

namespace Ecma262.Runtime.Runner.RecordJobs
open JobSchedule ScheduleAudit Series
set_option maxHeartbeats 1600000

inductive Status where
  | normal | threw | syntaxError | unhandled | tracker | imports | pending | abrupt
  deriving DecidableEq

def status (out : Outcome (ParseResult Completion)) (f : Heap) : Status :=
  match out with
  | .ok (.ok (.normal _)) =>
    if Rejections.settled f then .normal else
      match ScriptJobs.cause f with
      | .unhandled => .unhandled
      | .tracker => .tracker
      | .imports => .imports
      | .other => .pending
  | .ok (.ok (.throw _)) | .error (.thrown _) => .threw
  | .ok (.error _) => .syntaxError
  | _ => .abrupt

theorem normal_iff : status out f = .normal ↔
    (∃ v, out = .ok (.ok (.normal v))) ∧ synchronous {f with rejectionEvents := []} = true ∧
      Rejections.Balanced [] f.rejectionEvents := by
  rw [← Rejections.settled_iff]
  rcases out with (err|(_|(_|_|_|_|_)))
  · cases err <;> simp [status]
  all_goals simp [status]
  cases ScriptJobs.cause f <;> simp

variable {δ : Dispatch} {r : Realm} {src : SourceText}

/-- The empty stack at the start of the schedule follows a real
transition from the successful initialization. -/
theorem Source.started (x : Source δ r src) :
    Runs δ empty (do initializeHostDefinedRealm r; Program.issue (.replaceContexts []))
      {x.initialized with contexts := []} (.ok ()) :=
  x.setup.bind_normal (.step .replaceContexts .done)

theorem Source.normal (x : Source δ r src)
    (ok : status x.schedule.outcome x.schedule.final = .normal) :
    (∃ v, Runs δ (entry r {x.initialized with contexts := []}) (script r src)
      x.schedule.returned (.ok (.ok (.normal v)))) ∧
    Rejections.Balanced [] x.schedule.final.rejectionEvents ∧
    synchronous {x.schedule.final with rejectionEvents := []} = true ∧
    Nonempty (Memory.ExecutionWitness (Waiters.execution δ.host.agentSignifier x.schedule.final)) ∧
    ∃ plan : Plan, plan.final = x.schedule.final ∧
      plan.rows.length = 4 * (x.schedule.events.length + 1) ∧
      ∀ activity, RunJobs (environment δ r) (plan.trace δ.host.agentSignifier activity) := by
  obtain ⟨⟨v,eq⟩,quiet,balanced⟩ := normal_iff.mp ok
  have evaluated := x.schedule.evaluated
  rw [eq] at evaluated
  obtain ⟨posts,rows,_,_,len,sound⟩ := x.schedule.scheduled
  exact ⟨⟨v,evaluated⟩,balanced,quiet,⟨x.verified.witness⟩,
    _,rfl,len,fun activity => (sound activity).1⟩

end Ecma262.Runtime.Runner.RecordJobs
