module

public import Ecma262.Runtime.Runner.Waiters.Timing

@[expose] public section

namespace Ecma262.Runtime.Runner.Waiters.Timers
open JobSchedule ScheduleAudit
set_option maxHeartbeats 1600000

/-- One ordered history for Promise batches and the timers between them.
A repeated job is recorded once for each actual selection. -/
inductive Tick where
  | promise (e : ScheduleAudit.Entry)
  | timer (h : Heap) (s : Supply) (job : ScheduledWaitTimeout) (f : Heap) (next : Supply)

def Tick.promiseList : Tick → List ScheduledPromiseJob
  | .promise e => [e.job]
  | .timer .. => []

def Tick.origin (r : Realm) : Tick → Prop
  | .promise e => Origin r e
  | .timer .. => True

def Tick.scheduled (δ : Dispatch) (r : Realm) : Tick → Prop
  | .promise e => RunJobAt (environment δ r) δ.host.agentSignifier e.before (.promise e.job)
      (e.ready (fun _ => r) r) e.done e.after
  | .timer h s job f next =>
    h.promiseJobs = [] ∧ RunJob (environment δ r) δ.host.agentSignifier h (.waitTimeout job) f ∧
      AfterDelay (.ofMillis (base h s)) (.ofMillis next.earliestUTC.val.toNat) job.delay

inductive Timeline (δ : Dispatch) (r : Realm) :
    Heap → List Tick → List Emission → Heap → Prop where
  | done (idle : h.contexts = []) (empty : h.promiseJobs = []) (timers : h.waitTimeouts = []) :
      Timeline δ r h [] [] h
  | promise (turn : Turn δ r e) (head : e.before.promiseJobs = e.job :: remaining)
      (emitted : Journal remaining es e.after.promiseJobs)
      (rest : Timeline δ r e.after ts later f) :
      Timeline δ r e.before (.promise e :: ts) (es ++ later) f
  | timer (empty : h.promiseJobs = []) (step : Fires δ h s job mid next)
      (emitted : Journal [] es mid.promiseJobs) (rest : Timeline δ r mid ts later f) :
      Timeline δ r h (.timer h s job mid next :: ts) (es ++ later) f

variable {δ : Dispatch} {r : Realm} {h mid f : Heap} {ts : List Tick} {es : List Emission}

theorem Timeline.delivered (history : Timeline δ r h ts es f) :
    ts.flatMap Tick.promiseList = h.promiseJobs ++ es.map Emission.scheduled := by
  induction history with
  | done _ empty _ => simp [empty]
  | promise _ head emitted _ ih => simp [Tick.promiseList,ih,head,emitted.contents]
  | timer empty _ emitted _ ih => simp [Tick.promiseList,ih,empty,emitted.contents]

theorem Timeline.allowed (history : Timeline δ r h ts es f) :
    ∀ j ∈ ts.flatMap Tick.promiseList, Allowed δ.host.agentSignifier j := by
  induction history with
  | done => simp
  | promise turn _ _ _ ih => simpa [Tick.promiseList] using And.intro turn.admitted ih
  | timer _ _ _ _ ih => simpa [Tick.promiseList] using ih

theorem Timeline.jobs (history : Timeline δ r h ts es f)
    (localAgent : r.agentSignifier = δ.host.agentSignifier) :
    ∀ t ∈ ts, t.origin r → t.scheduled δ r := by
  induction history with
  | done => simp
  | promise turn _ _ _ ih =>
    rw [List.forall_mem_cons]
    exact ⟨turn.scheduled localAgent,ih⟩
  | timer empty fire _ _ ih =>
    rw [List.forall_mem_cons]
    exact ⟨fun _ => ⟨empty,fire.scheduled localAgent⟩,ih⟩

theorem Promises.prepend (batch : Promises δ r h jobs mid)
    (tail : Timeline δ r mid ts es f) :
    ∃ ticks log, Timeline δ r h (ticks ++ ts) (log ++ es) f ∧
      ticks.flatMap Tick.promiseList = jobs := by
  obtain ⟨entries,path,rfl,turns⟩ := batch.turns
  clear batch
  induction path with
  | nil => exact ⟨[],[],tail,rfl⟩
  | @cons _ _ entry _ _ head exec _ ih =>
    obtain ⟨ticks,later,rest,eq⟩ := ih tail (fun _ mem => turns _ (.tail _ mem))
    obtain ⟨posts,log⟩ := journal exec
    unfold ScheduleAudit.Entry.ready at log
    simp only [head,List.tail_cons] at log
    refine ⟨.promise entry :: ticks,posts ++ later,?_,by simp [Tick.promiseList,eq]⟩
    rw [List.cons_append,List.append_assoc]
    exact .promise (turns _ (.head _)) head log rest

theorem Service.timeline (service : Service δ r h f) : ∃ ts es, Timeline δ r h ts es f := by
  induction service with
  | done batch noTimers =>
    obtain ⟨idle,empty⟩ := batch.drained.ends
    obtain ⟨_,_,path,_⟩ := batch.prepend (.done idle empty noTimers)
    exact ⟨_,_,path⟩
  | timeout batch fire _ ih =>
    obtain ⟨_,_,tail⟩ := ih
    have empty := batch.drained.ends.2
    rename_i after _ _ _ _ _
    have posted : ∃ posts, Journal [] posts after.promiseJobs := by
      cases fire with
      | run _ _ _ _ execute =>
        obtain ⟨es,log⟩ := journal execute
        unfold prepared at log
        simp only [empty] at log
        exact ⟨_,log⟩
    obtain ⟨_,_,path,_⟩ := batch.prepend (.timer empty fire posted.choose_spec tail)
    exact ⟨_,_,path⟩

end Ecma262.Runtime.Runner.Waiters.Timers
