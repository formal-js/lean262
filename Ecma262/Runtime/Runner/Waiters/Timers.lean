module

public import Ecma262.Runtime.Runner.Modules
public import Ecma262.Runtime.JobSchedule

@[expose] public section

namespace Ecma262.Runtime.Runner.Waiters.Timers
open Memory.Waiters

def base (h : Heap) (s : Supply) := (Instant.later h.lastUTC s.earliestUTC).val.toNat

/-- Retain both the host delay and the live-record deadline. The latter
is checked a second time by the expire operation if still registered. -/
structure Appointment (h : Heap) (s : Supply) (job : ScheduledWaitTimeout) where
  now : Date.Time
  valid : JobSchedule.ValidDelay job.delay
  chosen : Instant.delivery (base h s) job.delay job.record.timeoutTime = some now

def appointment (h : Heap) (s : Supply) (job : ScheduledWaitTimeout) :
    Except String (Appointment h s job) :=
  if valid : job.delay.isFinite = true ∧ job.delay.lessThan .zero = some false then
    match chosen : Instant.delivery (base h s) job.delay job.record.timeoutTime with
    | some now => .ok ⟨now,valid,chosen⟩
    | none => .error "no representable UTC time for the selected timeout job"
  else .error "invalid delay in timeout queue"

variable {δ : Dispatch} {h f : Heap} {s : Supply} {job : ScheduledWaitTimeout}

def Appointment.elapsed (a : Appointment h s job) : Time :=
  .ofMillis (a.now.val.toNat - base h s)

theorem Appointment.ready (a : Appointment h s job) : a.elapsed.atLeast job.delay :=
  (Instant.delivery_ready a.valid.1 a.chosen).2.2

def prepared (h : Heap) (job : ScheduledWaitTimeout) (rest : List ScheduledWaitTimeout) : Heap :=
  {h with contexts := [{realm := job.realm}], waitTimeouts := rest}

/-- The timer callback is the specification's closure. Selection, the
execution context and restoration are independent of its return value. -/
inductive Fires (δ : Dispatch) (h : Heap) (s : Supply) (job : ScheduledWaitTimeout) :
    Heap → Supply → Prop
  | run (idle : h.contexts = []) (pending : h.waitTimeouts = job :: rest)
      (owner : job.realm.agentSignifier = δ.host.agentSignifier)
      (a : Appointment h s job)
      (execute : Runs δ (prepared h job rest) (AtomicWait.timeoutJob job.key job.record)
        finish (.ok ())) (floor : next.earliestUTC = a.now) :
      Fires δ h s job {finish with contexts := []} next

theorem Fires.operational (step : Fires δ h s job f next) :
    ∃ elapsed, AtomicWait.RunTimeoutJob δ h job elapsed f := by
  cases step with
  | run idle pending owner a execute =>
    exact ⟨_,.run (left := []) (stack := []) idle pending a.ready owner (by simp) execute⟩

theorem Fires.trace (iso : δ.host.isolatedWaiters = true) (step : Fires δ h s job f next) :
    Trace.Between δ h f := by
  cases step with
  | run _ _ _ _ execute =>
    have got := Trace.runtime iso execute
    exact got

structure Delivery (δ : Dispatch) (h : Heap) (s : Supply) (job : ScheduledWaitTimeout) where
  heap : Heap
  next : Supply
  proof : Fires δ h s job heap next

def fire (frames : Frames δ) (fuel : Nat) (h : Heap) (s : Supply)
    (job : ScheduledWaitTimeout) (rest : List ScheduledWaitTimeout)
    (idle : h.contexts = []) (pending : h.waitTimeouts = job :: rest) :
    Except String (Delivery δ h s job) := do
  if owner : job.realm.agentSignifier = δ.host.agentSignifier then
    match appointment h s job with
    | .error message => throw message
    | .ok a => do
      let ⟨_,out,next,proof⟩ ← evaluateWith δ frames fuel {s with earliestUTC := a.now}
        (prepared h job rest) (AtomicWait.timeoutJob job.key job.record)
      match out, proof with
      | .ok (), ok => return ⟨_,{next with earliestUTC := a.now},.run idle pending owner a ok rfl⟩
      | .error _, _ => throw "timeout job completed abruptly"
  else throw "timeout job belongs to another agent"

end Ecma262.Runtime.Runner.Waiters.Timers
