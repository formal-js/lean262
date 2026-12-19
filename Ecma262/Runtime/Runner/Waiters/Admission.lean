module

public import Ecma262.Runtime.ScheduleAudit.Delivery
public import Ecma262.Runtime.Runner.Waiters.Timers

@[expose] public section

namespace Ecma262.Runtime.Runner.Waiters.Timers
open JobSchedule ScheduleAudit
set_option maxHeartbeats 1800000

def admits (a : Agent) (j : ScheduledPromiseJob) : Bool :=
  (Enqueue.mk a (.promise j)).target == a &&
  match j.job with
  | .reaction reaction _ => j.realm.isSome == reaction.handler.isSome
  | .thenable .. => j.realm.isSome

theorem admits_iff : admits a j = true ↔ Allowed a j := by
  unfold admits Allowed
  rw [Bool.and_eq_true,beq_iff_eq]
  cases j.job <;> simp

/-- In every batch, keep the invocation witnesses supplied by checkJob,
including the restricted execution for every job with a null realm. -/
structure Promises (δ : Dispatch) (r : Realm) (h : Heap)
    (jobs : List ScheduledPromiseJob) (f : Heap) : Prop where
  drained : Drained δ (fun _ => r) r h jobs f
  entries : ∃ es, ScheduleAudit.Path δ (fun _ => r) r h es f ∧ es.map Entry.job = jobs ∧
    ∀ e ∈ es, Allowed δ.host.agentSignifier e.job ∧
      (e.job.realm = none → e.exec (withoutFunctionCode δ) (fun _ => r) r)

structure PromiseBatch (δ : Dispatch) (r : Realm) (h : Heap) where
  heap : Heap
  next : Supply
  jobs : List ScheduledPromiseJob
  proof : Promises δ r h jobs heap

def certifiedDrain {δ : Dispatch} (frames : Frames δ) (r : Realm) (fuel limit : Nat)
    (s : Supply) (h : Heap) : Except String (PromiseBatch δ r h) :=
  match ok : drain δ frames (fun _ => r) r fuel limit s h with
  | .error why => .error why
  | .ok batch =>
    if good : batch.jobs.all (admits δ.host.agentSignifier) then
      .ok ⟨batch.heap,batch.next,batch.jobs,batch.proof,by
        obtain ⟨es,path,eq,restricted⟩ := certified_path ok
        refine ⟨es,path,eq,fun e mem => ⟨admits_iff.mp ?_,restricted e mem⟩⟩
        apply List.all_eq_true.mp good
        rw [← eq]
        exact List.mem_map_of_mem mem⟩
    else .error "Promise job has an invalid agent or handler realm"

/-- Promise and timeout jobs share a single agent, but use different
preparation stacks. A Promise job retains the issuing Script or Module. -/
def environment (δ : Dispatch) (initial : Realm) : JobSchedule.Environment where
  dispatch _ := δ
  initial _ := initial
  prepare _ job := .issue (.replaceContexts (match job with
    | .promise p => [jobContext (fun _ => initial) initial p]
    | _ => [{realm := job.realm.getD initial}]))
  cleanup _ _ := .issue (.replaceContexts [])

variable {δ : Dispatch} {r : Realm} {h f : Heap} {e : ScheduleAudit.Entry}

def Origin (r : Realm) (e : ScheduleAudit.Entry) : Prop :=
  e.job.realm.isSome = true → ∀ s, e.job.origin = some s →
    recordRealm e.before s = some r

theorem promise_ready (localAgent : r.agentSignifier = δ.host.agentSignifier)
    (allowed : Allowed δ.host.agentSignifier e.job) (record : Origin r e) :
    Job.ready (.promise e.job) δ.host.agentSignifier (e.ready (fun _ => r) r) := by
  refine ⟨?_,?_,?_⟩
  · intro realm eq
    have target := allowed.1
    unfold Enqueue.target at target
    rw [eq] at target
    exact target
  · intro ctx mem
    obtain rfl := List.mem_singleton.mp mem
    simp [jobContext]
    cases e.job.origin <;> exact localAgent
  · intro nonNull
    obtain ⟨stack,active,consistent⟩ := Runner.prepared (fun _ => r) r e.job nonNull
    refine ⟨stack,active,?_⟩
    intro id origin
    obtain ⟨ctx,found,realm⟩ := consistent id origin
    refine ⟨ctx,found,?_⟩
    rw [realm]
    cases id <;> exact record nonNull _ origin

theorem begins (localAgent : r.agentSignifier = δ.host.agentSignifier)
    (idle : e.before.contexts = []) (pending : e.before.promiseJobs = e.job :: more)
    (invoke : Invoke δ r (e.ready (fun _ => r) r) (.promise e.job) e.done)
    (allowed : Allowed δ.host.agentSignifier e.job) (record : Origin r e) :
    RunJobAt (environment δ r) δ.host.agentSignifier e.before (.promise e.job)
      (e.ready (fun _ => r) r) e.done e.after := by
  refine .run ⟨rfl,localAgent⟩ idle (.promise pending) ?_ (promise_ready localAgent allowed record)
    invoke (.step .replaceContexts .done) rfl
  unfold ScheduleAudit.Entry.ready
  rw [pending,List.tail_cons]
  exact .step .replaceContexts .done

/-- An entry keeps the exact queue head, actual return heap and
restricted dispatch witness. Only record provenance is conditional. -/
structure Turn (δ : Dispatch) (r : Realm) (e : ScheduleAudit.Entry) : Prop where
  idle : e.before.contexts = []
  oldest : ∃ more, e.before.promiseJobs = e.job :: more
  admitted : Allowed δ.host.agentSignifier e.job
  invocation : Invoke δ r (e.ready (fun _ => r) r) (.promise e.job) e.done

theorem Turn.scheduled (turn : Turn δ r e)
    (localAgent : r.agentSignifier = δ.host.agentSignifier) (record : Origin r e) :
    RunJobAt (environment δ r) δ.host.agentSignifier e.before (.promise e.job)
      (e.ready (fun _ => r) r) e.done e.after := by
  obtain ⟨_,head⟩ := turn.oldest
  exact begins localAgent turn.idle head turn.invocation turn.admitted record

theorem Promises.turns (batch : Promises δ r h jobs f) :
    ∃ es, ScheduleAudit.Path δ (fun _ => r) r h es f ∧ es.map ScheduleAudit.Entry.job = jobs ∧
      ∀ e ∈ es, Turn δ r e := by
  obtain ⟨es,path,eq,valid⟩ := batch.entries
  refine ⟨es,path,eq,?_⟩
  clear batch eq
  induction path with
  | nil => simp
  | @cons entry _ _ _ idle head body _ ih =>
    intro e mem
    rcases List.mem_cons.mp mem with rfl | later
    · obtain ⟨allowed,restricted⟩ := valid _ (.head _)
      exact ⟨idle,⟨_,head⟩,allowed,.promise (result := e.result) body restricted⟩
    · exact ih (fun _ inside => valid _ (.tail _ inside)) e later

end Ecma262.Runtime.Runner.Waiters.Timers
