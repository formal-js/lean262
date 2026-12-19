module

public import Ecma262.Runtime.Runner.Waiters.Service

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Runner.Waiters.Timers
open JobSchedule

private theorem scaled_add (i j k : Nat) :
    scaled (.ofMillis (i+j)) k = scaled (.ofMillis i) k + scaled (.ofMillis j) k := by
  induction k with
  | zero => simp only [scaled,Memory.Waiters.Time.ofMillis,Memory.Waiters.Time.ofTicks,
      Nat.add_mul,Nat.mul_add]
  | succ k ih =>
    rw [scaled,scaled,scaled,ih,Nat.mul_add]
    rfl

variable {δ : Dispatch} {h f : Heap} {s : Supply} {job : ScheduledWaitTimeout}

/-- Time passes while an earlier job executes. Even the interval from
the most recent idle boundary suffices for this timer's full delay. -/
theorem Appointment.afterDelay (a : Appointment h s job) :
    AfterDelay (.ofMillis (base h s)) (.ofMillis a.now.val.toNat) job.delay := by
  have le : base h s ≤ a.now.val := (Memory.Waiters.Instant.delivery_ready a.valid.1 a.chosen).1
  refine ⟨a.valid,a.elapsed,?_,a.ready⟩
  intro n
  have eq := scaled_add (base h s) (a.now.val.toNat - base h s) n
  rw [Nat.add_sub_of_le (by omega)] at eq
  unfold elapsed
  omega

/-- The prepared stack contains the captured realm. The job runs on
that realm's agent, with no user code wrapped around the closure. -/
theorem Fires.scheduled (step : Fires δ h s job f next)
    (localAgent : initial.agentSignifier = δ.host.agentSignifier) :
    RunJob (environment δ initial) δ.host.agentSignifier h (.waitTimeout job) f ∧
    AfterDelay (.ofMillis (base h s)) (.ofMillis next.earliestUTC.val.toNat) job.delay := by
  cases step with
  | run idle pending owner a execute floor =>
    refine ⟨⟨_,_,.run ⟨rfl,localAgent⟩ idle (.waitTimeout (left := []) pending)
      (.step .replaceContexts .done) ?_ (.waitTimeout execute)
      (.step .replaceContexts .done) rfl⟩,floor.symm ▸ a.afterDelay⟩
    refine ⟨?_,?_,trivial⟩
    · intro r found
      cases found
      exact owner
    · intro ctx mem
      change ctx ∈ [({realm := job.realm} : ExecutionContext)] at mem
      cases List.mem_singleton.mp mem
      exact owner


set_option maxHeartbeats 2500000 in
/-- Every execution, including abrupt ones, preserves the lower bound
on the next simulated clock read. The explicit clock stream is separate. -/
theorem monotone {p : Program α} (run : Runs δ h p f out) : h.lastUTC.val ≤ f.lastUTC.val := by
  induction run using Runs.rec
    (motive_2 := fun {_ _} a _ _ b _ _ => a.lastUTC.val ≤ b.lastUTC.val)
    (motive_3 := fun {_} a _ b _ _ _ => a.lastUTC.val ≤ b.lastUTC.val)
    (motive_4 := fun a _ _ _ b _ => a.lastUTC.val ≤ b.lastUTC.val)
    (motive_5 := fun {_} a _ b _ _ => a.lastUTC.val ≤ b.lastUTC.val)
  all_goals try first
    | exact Int.le_refl _
    | assumption
    | apply Int.le_trans <;> assumption
  case saveGenerator => exact id
  case generatorPause point _ _ _ _ _ _ _ _ ih => cases point <;> exact ih
  case growBuffer allowed ih => cases allowed <;> exact ih

theorem drained_monotone (jobs : Drained δ owner r h queue f) :
    h.lastUTC.val ≤ f.lastUTC.val := by
  induction jobs with
  | done => exact Int.le_refl _
  | next step _ ih =>
    cases step with
    | run _ _ _ run =>
      have ge := monotone run
      exact Int.le_trans ge ih

theorem Service.monotoneUTC (service : Service δ r h f) : h.lastUTC.val ≤ f.lastUTC.val := by
  induction service with
  | done jobs => exact drained_monotone jobs.drained
  | timeout jobs delivery _ ih =>
    cases delivery with
    | run _ _ _ _ execute =>
      have ge := monotone execute
      exact Int.le_trans (drained_monotone jobs.drained) (Int.le_trans ge ih)

end Ecma262.Runtime.Runner.Waiters.Timers
