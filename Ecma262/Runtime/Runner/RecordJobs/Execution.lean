module

public import Ecma262.Runtime.Runner.RecordJobs

@[expose] public section

namespace Ecma262.Runtime.Runner.RecordJobs
open JobSchedule ScheduleAudit
set_option maxHeartbeats 1800000

def quiet (h : Heap) (a : Agent) : Bool :=
  h.waitTimeouts.isEmpty && h.cleanupJobs.isEmpty && (h.waiters.jobs a).isEmpty

theorem quiet_iff : quiet h a = true ↔ Quiet h a := by
  simp [quiet,Quiet,and_assoc]

/-- An initial job records an uncaught exception as an outcome. The host
clears the suspended initial context before selecting any queued work. -/
def release (p : Program α) : Program (Outcome α) := do
  let result ← p.capture
  Program.issue (.replaceContexts [])
  return result

structure Execution (δ : Dispatch) (initial : Realm) (h : Heap) (p : Program α) where
  outcome : Outcome α
  returned : Heap
  final : Heap
  events : List Event
  next : Supply
  same : initial.agentSignifier = δ.host.agentSignifier
  idle : h.contexts = []
  empty : Queues h δ.host.agentSignifier []
  evaluated : Runs δ (entry initial h) p returned outcome
  history : History δ initial {returned with contexts := []} events final
  isolated : ∀ e ∈ events, Quiet e.before δ.host.agentSignifier
  ended : Quiet final δ.host.agentSignifier

def execute (δ : Dispatch) (frames : Frames δ) (initial : Realm) (fuel limit : Nat)
    (s : Supply) (h : Heap) (p : Program α) : Except String (Execution δ initial h p) := do
  let agent := δ.host.agentSignifier
  if same : initial.agentSignifier = agent then
    if idle : h.contexts.isEmpty then
      if empty : h.promiseJobs.isEmpty && quiet h agent then
        let ⟨mid,out,ns,ran⟩ ← evaluateWith δ frames fuel s (entry initial h) p
        let batch ← drain δ frames initial fuel limit ns {mid with contexts := []}
        if done : quiet batch.heap agent then
          if isolated : batch.events.all (fun e => quiet e.before agent) then
            have start := Bool.and_eq_true_iff.mp empty
            return ⟨out,mid,batch.heap,batch.events,batch.next,same,List.isEmpty_iff.mp idle,
              ⟨List.isEmpty_iff.mp start.1,quiet_iff.mp start.2⟩,ran,batch.proof,
              fun e mem => quiet_iff.mp (List.all_eq_true.mp isolated e mem),quiet_iff.mp done⟩
          else throw "non-Promise work at a Promise job boundary"
        else throw "non-Promise work at end of schedule"
      else throw "initial job queues are not empty"
    else throw "active execution context before initial job"
  else throw "initial realm belongs to another agent"

variable {δ : Dispatch} {initial : Realm} {h f : Heap} {p : Program α} {es : List Event}

theorem History.length (history : History δ initial h es f) (layout : Layout es rows) :
    rows.length + h.promiseJobs.length = 4 * es.length := by
  induction history generalizing rows with
  | done _ empty => cases layout; simp [empty]
  | next _ head _ _ ih =>
    cases layout with
    | cons log rest =>
      have tail := ih rest
      have growth := congrArg List.length log.contents
      simp only [head,List.tail_cons,List.length_append,List.length_map] at growth
      simp only [List.length_append,block_length,List.length_map,head,List.length_cons]
      omega

/-- Successful search entails a complete schedule with an exact idle
suffix, even when the initial program threw or two emissions coincide. -/
theorem Execution.scheduled (x : Execution δ initial h p) :
    ∃ posts rows, Journal [] posts x.returned.promiseJobs ∧ Layout x.events rows ∧
      let plan := arrange (first initial h (release p)) (block h (entry initial h)
        {x.returned with contexts := []} (first initial h (release p)).job
        (posts.map Emission.post) ++ rows) x.final
      let agent := δ.host.agentSignifier
      plan.rows.length = 4 * (x.events.length + 1) ∧
      ∀ activity, RunJobs (environment δ initial) (plan.trace agent activity) ∧
        ∀ n, 4 * (x.events.length + 1) ≤ n →
          (plan.trace agent activity).heap n agent = x.final ∧
          (plan.trace agent activity).issued n = none ∧
          (plan.trace agent activity).begins n = none := by
  have ran : Runs δ (entry initial h) (release p) {x.returned with contexts := []} (.ok x.outcome) :=
    x.evaluated.capture.bind_normal (.step .replaceContexts .done)
  obtain ⟨posts,rows,log,layout,schedule⟩ :=
    schedule_drain x.same x.idle x.empty ran x.history x.isolated x.ended
  refine ⟨posts,rows,log,layout,?_⟩
  intro plan agent
  have length : plan.rows.length = 4 * (x.events.length + 1) := by
    have count := x.history.length layout
    rw [log.contents,List.nil_append,List.length_map] at count
    simp only [plan,arrange,List.length_cons,List.length_append,block_length,List.length_map]
    omega
  exact ⟨length,fun activity => ⟨schedule activity,fun n le =>
    plan.stopped agent activity n (length ▸ le)⟩⟩

end Ecma262.Runtime.Runner.RecordJobs
