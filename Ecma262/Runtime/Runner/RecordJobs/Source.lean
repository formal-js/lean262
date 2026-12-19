module

public import Ecma262.Runtime.Runner.RecordJobs.Execution
public import Ecma262.Runtime.Runner.Series.Rejections

@[expose] public section

namespace Ecma262.Runtime.Runner.RecordJobs
open JobSchedule ScheduleAudit
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {initial : Realm} {h f : Heap} {p : Program α}

theorem Event.reached {e : Event} (iso : δ.host.isolatedWaiters = true)
    (ok : e.checked δ initial) : Waiters.Trace.Between δ e.before e.after := by
  cases ok.2 with
  | run _ _ select prepare _ invoke _ _ =>
    cases select with
    | promise head =>
      cases invoke with
      | promise run _ =>
        have begin := Waiters.Trace.runtime (δ := δ) iso prepare
        have invoke := Waiters.Trace.runtime (δ := δ) iso run
        exact fun tr => invoke (begin tr)

theorem History.reached (iso : δ.host.isolatedWaiters = true) (history : History δ initial h es f) :
    Waiters.Trace.Between δ h f := by
  induction history with
  | done => exact id
  | next checked _ _ _ ih => exact fun tr => ih (Event.reached iso checked tr)

theorem Execution.reached (x : Execution δ initial h p) (iso : δ.host.isolatedWaiters = true)
    (prior : Waiters.Reached δ h) : Waiters.Reached δ x.final :=
  by
    have step := Waiters.Trace.runtime iso x.evaluated
    exact x.history.reached iso (step prior)

/-- The source host initializes once before handing the empty execution
stack to the job scheduler. The memory execution includes initialization
as well as the Script and every reaction, in order. -/
structure Source (δ : Dispatch) (r : Realm) (src : SourceText) where
  initialized : Heap
  setup : Runs δ empty (initializeHostDefinedRealm r) initialized (.ok ())
  schedule : Execution δ r {initialized with contexts := []} (script r src)
  verified : Waiters.Verified δ.host.agentSignifier δ.host.agentCanSuspend schedule.final

def run (policies : RealmLayout.Policies) (src : SourceText)
    (parseBudget fuel limit : Nat) :
    Except String (Source (dispatch (RealmLayout.realm policies) (isolatedHost policies.agentSignifier policies.agentCanSuspend))
      (RealmLayout.realm policies) src) := do
  let r := RealmLayout.realm policies
  let host := isolatedHost policies.agentSignifier policies.agentCanSuspend
  let δ := dispatch r host
  let ⟨h,.ok (),s,init⟩ ← withReader (startRealm r host fuel) (chartReader parseBudget)
    | throw "realm initialization completed abruptly"
  let jobs ← execute δ (frames r host) r fuel limit s {h with contexts := []} (script r src)
  have started := Waiters.Trace.runtime (δ := δ) rfl init
  have reached := jobs.reached rfl (started .start)
  match Waiters.certify _ _ jobs.final reached with
  | .error why => throw why
  | .ok proof => return ⟨h,init,jobs,proof.down⟩

end Ecma262.Runtime.Runner.RecordJobs
