module

public import Ecma262.Runtime.ScheduleAudit.Limits
public import Ecma262.Runtime.ScheduleAudit.Delivery

@[expose] public section

namespace Ecma262.Runtime.ScheduleAudit
open JobSchedule

/-- The host consumes the outcome of the initial computation. The job
itself always returns normally, even for an uncaught script exception.
Promise jobs are still required to return normally on their own. -/
def initialJob (p : Program α) : Program Unit := do
  let _ ← p.capture
  return ()

def firstPost (host : LocalHost) (h : Heap) (p : Program α) : Post :=
  ⟨{h with contexts := []},.generic host.initial (initialJob p)⟩

def seriesPlan (host : LocalHost) (h : Heap) (body : Program α) (returned final : Heap)
    (posts : List Emission) (rows : List Row) : Plan :=
  let first := firstPost host h body
  arrange first (block first.heap h returned first.job (posts.map Emission.post) ++ rows) final

variable {host : LocalHost} {h returned final : Heap} {body : Program α} {es : List Entry}
    {outcome : Outcome α}

theorem initial (run : Runs host.dispatch h body returned outcome)
    (localStack : ∀ ctx ∈ h.contexts, ctx.realm.agentSignifier = host.agent)
    (idle : returned.contexts = []) :
    let first := firstPost host h body
    RunJobAt (host.env h.contexts) host.agent first.heap first.job h returned returned := by
  intro first
  refine .run ⟨host.localAgent,rfl⟩ rfl .generic (.step .replaceContexts .done)
    ⟨?_,localStack,trivial⟩ (.generic (run.capture.bind_normal .done)) ?_ idle
  · intro r eq; cases eq; rfl
  · have eq : {returned with contexts := []} = returned := by rw [← idle]
    refine .step .replaceContexts ?_
    rw [eq]
    exact .done

/-- From an arbitrary finite computation and its compatible finite drain,
construct a complete schedule. No event, timestamp, launch, or delivery
witness is a hypothesis. Enqueues from the initial computation and from
each subsequent invocation are retained separately. -/
theorem schedule_path (run : Runs host.dispatch h body returned outcome)
    (localStack : ∀ ctx ∈ h.contexts, ctx.realm.agentSignifier = host.agent)
    (empty : h.promiseJobs = []) (quiet : Quiet h host.agent)
    (path : Path host.dispatch host.owner host.initial returned es final)
    (conditions : ∀ e ∈ es, Compatible host e) (ended : Quiet final host.agent) :
    ∃ posts rows, Journal [] posts returned.promiseJobs ∧ Layout host es rows ∧
      ∀ activity, RunJobs (host.env h.contexts)
        ((seriesPlan host h body returned final posts rows).trace host.agent activity) := by
  obtain ⟨posts,events⟩ := journal run
  rw [empty] at events
  obtain ⟨rows,series,layout⟩ := path.series conditions ended h.contexts
  have complete := events.contents
  rw [List.nil_append] at complete
  have idle : returned.contexts = [] := by cases path <;> assumption
  let first := firstPost host h body
  have entry : Queues first.heap host.agent [] := ⟨empty,quiet⟩
  have allowed : Admits host.agent first := ⟨rfl,(fun _ eq => by cases eq),trivial⟩
  refine ⟨posts,rows,events,layout,fun activity =>
    schedule ⟨host.localAgent,rfl⟩ entry allowed
      (.cons (rows := rows) (q := []) entry (initial run localStack idle)
        (admissible_journal events (path.allowed conditions)) ?_) activity⟩
  rw [complete,List.map_map] at series
  rw [List.nil_append,List.map_map]
  exact series

/-- The additional checks for the concrete host refer only to individual
snapshots of the finite runner path. In particular there is no premise
quantifying over hypothetical host schedules. -/
theorem schedule_drain {frames : Runner.Frames host.dispatch} {fuel count : Nat}
    {supply : Runner.Supply} {batch : Runner.Batch host.dispatch host.owner host.initial returned}
    (run : Runs host.dispatch h body returned outcome)
    (localStack : ∀ ctx ∈ h.contexts, ctx.realm.agentSignifier = host.agent)
    (empty : h.promiseJobs = []) (quiet : Quiet h host.agent)
    (drain : Runner.drain host.dispatch frames host.owner host.initial fuel count supply returned =
      .ok batch) :
    ∃ entries, Path host.dispatch host.owner host.initial returned entries batch.heap ∧
      entries.map Entry.job = batch.jobs ∧
      ((∀ e ∈ entries, ContextValid host e) → Quiet batch.heap host.agent →
        ∃ posts rows, Journal [] posts returned.promiseJobs ∧ Layout host entries rows ∧
          ∀ activity, RunJobs (host.env h.contexts)
            ((seriesPlan host h body returned batch.heap posts rows).trace host.agent activity)) := by
  obtain ⟨entries,path,jobs,restricted⟩ := certified_path drain
  refine ⟨entries,path,jobs,fun valid => schedule_path run localStack empty quiet path ?_⟩
  exact fun e mem => ⟨valid e mem,restricted e mem⟩

theorem block_length (h ready done : Heap) (j : Job) (posts : List Post) :
    (block h ready done j posts).length = posts.length + 3 := by
  simp [block]

/-- Each new enqueue in an invocation costs one extra observation.
The queue lengths telescope, so the total size depends only on the
number of delivered occurrences, including duplicated closures. -/
theorem layout_length (path : Path host.dispatch host.owner host.initial h es final)
    (layout : Layout host es rows) :
    rows.length + h.promiseJobs.length = 4 * es.length := by
  induction path generalizing rows with
  | nil _ empty => cases layout; simp [empty]
  | @cons q entries entry last _ head _ tail ih =>
    cases layout with
    | @cons _ events _ _ log rest =>
      have step := ih rest
      have growth := congrArg List.length log.contents
      simp only [Entry.ready,head,List.tail_cons,List.length_append,List.length_map] at growth
      dsimp only [Entry.after] at step
      simp only [List.length_append,block_length,List.length_map,head,List.length_cons]
      omega

theorem series_length {returned : Heap} {posts : List Emission}
    (path : Path host.dispatch host.owner host.initial returned es final)
    (events : Journal [] posts returned.promiseJobs) (layout : Layout host es rows) :
    (seriesPlan host h body returned final posts rows).rows.length = 4 * (es.length+1) := by
  have length := layout_length path layout
  rw [events.contents,List.nil_append,List.length_map] at length
  simp only [seriesPlan,arrange,List.length_cons,List.length_append,block_length,List.length_map]
  omega

theorem Plan.stopped (s : Plan) (a : Agent) (activity : Nat → Prop) (n : Nat)
    (endOfTrace : s.rows.length ≤ n) :
    (s.trace a activity).heap n a = s.final ∧
      (s.trace a activity).issued n = none ∧ (s.trace a activity).begins n = none := by
  have row : s.atRow n = {heap := s.final} := by
    simp [atRow,List.getElem?_eq_none endOfTrace]
  exact ⟨by simp [trace,row],by simp [trace,row],still row rfl⟩

end Ecma262.Runtime.ScheduleAudit
