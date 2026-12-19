module

public import Ecma262.Runtime.ScheduleAudit.Sound
public import Ecma262.Runtime.ScheduleAudit.Runner

@[expose] public section

namespace Ecma262.Runtime.ScheduleAudit
open JobSchedule

/-- The single-agent Promise host uses the same dispatch, owner lookup,
and preparation stack as Runner.drain. A generic job runs the initial
program with its supplied caller stack. -/
structure LocalHost where
  dispatch : Dispatch
  owner : ScriptOrModule → Realm
  initial : Realm
  localAgent : dispatch.host.agentSignifier = initial.agentSignifier

def LocalHost.agent (host : LocalHost) := host.initial.agentSignifier

def LocalHost.env (host : LocalHost) (stack : ContextStack) : JobSchedule.Environment where
  dispatch _ := host.dispatch
  initial _ := host.initial
  prepare _ job := .issue (.replaceContexts (match job with
    | .promise p => [Runner.jobContext host.owner host.initial p]
    | _ => stack))
  cleanup _ _ := .issue (.replaceContexts [])

def Quiet (h : Heap) (a : Agent) :=
  h.waitTimeouts = [] ∧ h.cleanupJobs = [] ∧ h.waiters.jobs a = []

theorem quiet_queues (clear : Quiet h a) : Queues h a (h.promiseJobs.map Job.promise) := by
  unfold Queues
  obtain ⟨t,c,r⟩ := clear
  rw [t,c,r]
  induction h.promiseJobs with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨eq,x,y,z⟩ := ih
    exact ⟨congrArg (List.cons p) eq,x,y,z⟩

def Allowed (a : Agent) (j : ScheduledPromiseJob) : Prop :=
  (Enqueue.mk a (.promise j)).target = a ∧
  match j.job with
  | .reaction reaction _ => j.realm.isSome = reaction.handler.isSome
  | .thenable .. => j.realm.isSome = true

/-- Local data not asserted by the standalone runner: queue isolation,
agent ownership and the genuine heap records behind the owner function. -/
structure ContextValid (host : LocalHost) (e : Entry) : Prop where
  quiet : Quiet e.before host.agent
  allowed : Allowed host.agent e.job
  localStack : (Runner.jobContext host.owner host.initial e.job).realm.agentSignifier = host.agent
  records : e.job.realm.isSome = true → ∀ s, e.job.origin = some s →
    recordRealm e.before s = some (host.owner s)

structure Compatible (host : LocalHost) (e : Entry) : Prop extends ContextValid host e where
  restricted : e.job.realm = none →
    e.exec (withoutFunctionCode host.dispatch) host.owner host.initial

variable {host : LocalHost} {e : Entry} {h final : Heap} {es : List Entry}

theorem Compatible.ready (ok : Compatible host e) :
    Job.ready (.promise e.job) host.agent (e.ready host.owner host.initial) := by
  refine ⟨?_,?_,?_⟩
  · intro r eq
    have target := ok.allowed.1
    unfold Enqueue.target at target
    rw [eq] at target
    exact target
  · intro ctx mem
    obtain rfl := List.mem_singleton.mp mem
    exact ok.localStack
  · intro nonNull
    obtain ⟨stack,active,consistent⟩ :=
      Runner.prepared host.owner host.initial e.job nonNull
    refine ⟨stack,active,?_⟩
    intro id origin
    obtain ⟨ctx,found,realm⟩ := consistent id origin
    refine ⟨ctx,found,?_⟩
    rw [realm]
    cases id <;> exact ok.records nonNull _ origin

theorem Compatible.boundaries (ok : Compatible host e)
    (idle : e.before.contexts = []) (head : e.before.promiseJobs = e.job :: q)
    (body : e.exec host.dispatch host.owner host.initial) (stack : ContextStack) :
    RunJobAt (host.env stack) host.agent e.before (.promise e.job)
      (e.ready host.owner host.initial) e.done e.after := by
  refine .run ⟨host.localAgent,rfl⟩ idle (.promise head) ?_ ok.ready
    (.promise (result := e.result) body ok.restricted) (.step .replaceContexts .done) rfl
  unfold Entry.ready
  rw [head,List.tail_cons]
  exact .step .replaceContexts .done

theorem Path.allowed (path : Path host.dispatch host.owner host.initial h es final)
    (conditions : ∀ e ∈ es, Compatible host e) :
    ∀ j ∈ h.promiseJobs, Allowed host.agent j := by
  obtain ⟨posts,occurs⟩ := ScheduleAudit.drained path.drained
  intro j mem
  have listed : j ∈ es.map Entry.job := by rw [occurs]; exact List.mem_append_left _ mem
  obtain ⟨e,found,rfl⟩ := List.mem_map.mp listed
  exact (conditions e found).allowed

theorem admissible_journal (log : Journal q emissions after)
    (ok : ∀ j ∈ after, Allowed a j) :
    ∀ p ∈ emissions.map Emission.post, Admits a p := by
  intro p mem
  obtain ⟨event,member,rfl⟩ := List.mem_map.mp mem
  obtain ⟨owner,shape⟩ := ok event.scheduled (by
    rw [log.contents]
    exact List.mem_append_right _ (List.mem_map_of_mem member))
  exact ⟨owner,(fun _ eq => by cases eq),owner,rfl,shape⟩

/-- Relate a job-by-job runner history to the rows that the constructed
trace will expose. Each block uses precisely that invocation's entry and
return heaps, interspersed with the queue growth for that invocation. -/
inductive Layout (host : LocalHost) : List Entry → List Row → Prop where
  | nil : Layout host [] []
  | cons {entry : Entry} {posts : List Emission} {entries : List Entry} {rows : List Row}
      (events : Journal (entry.ready host.owner host.initial).promiseJobs posts entry.done.promiseJobs)
      (rest : Layout host entries rows) :
      Layout host (entry :: entries) (block entry.before (entry.ready host.owner host.initial)
        entry.done (.promise entry.job) (posts.map Emission.post) ++ rows)

/-- Assemble the exact snapshots of the runner. The jobs newly produced
by a callback need not be known before that callback executes. -/
theorem Path.series (path : Path host.dispatch host.owner host.initial h es final)
    (conditions : ∀ e ∈ es, Compatible host e) (quiet : Quiet final host.agent)
    (stack : ContextStack) :
    ∃ rows, Series (host.env stack) host.agent h (h.promiseJobs.map Job.promise) final rows ∧
      Layout host es rows := by
  induction path with
  | nil idle empty =>
    have queues := quiet_queues quiet
    rw [empty] at queues ⊢
    exact ⟨[],.nil queues,.nil⟩
  | @cons q entries entry last idle head body tail ih =>
    have restOK := fun e mem => conditions e (List.mem_cons_of_mem entry mem)
    have ok := conditions entry (.head _)
    obtain ⟨rows,rest,alignment⟩ := ih restOK quiet
    obtain ⟨posts,events⟩ := journal body
    have allowed := Path.allowed tail restOK
    have emitted := admissible_journal events allowed
    have after : entry.after.promiseJobs = q ++ posts.map Emission.scheduled := by
      have contents := events.contents
      unfold Entry.ready at contents
      simp only [head,List.tail_cons] at contents
      exact contents
    have queues := quiet_queues ok.quiet
    rw [head,List.map_cons] at queues ⊢
    refine ⟨_,.cons (rows := rows) queues (ok.boundaries idle head body stack) emitted ?_,.cons events alignment⟩
    rw [after,List.map_append,List.map_map] at rest
    rw [List.map_map]
    exact rest

end Ecma262.Runtime.ScheduleAudit
