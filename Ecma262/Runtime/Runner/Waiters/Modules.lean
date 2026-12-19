module

public import Ecma262.Runtime.Runner.Waiters.Service

@[expose] public section

namespace Ecma262.Runtime.Runner.Modules
open Waiters.Timers

/-- Launch, run the host queues, then observe live exports. The initial
derivation starts at a blank heap, including an empty waiter cluster. -/
inductive Timed (δ : Dispatch) (r : Realm) (entry : JSString) (units : List UnitSource)
    (inspect : ObjectId → Program α) : Heap → Outcome α → Prop where
  | abrupt (failed : Runs δ empty (do initializeHostDefinedRealm r; launch r entry units)
        h (.error e)) : Timed δ r entry units inspect h (.error e)
  | complete
      (started : Runs δ empty (do initializeHostDefinedRealm r; launch r entry units)
        h (.ok (m,promise)))
      (jobs : Service δ r h last)
      (observed : Runs δ last (observe r m promise inspect) final result) :
      Timed δ r entry units inspect final result

theorem Timed.reached (iso : δ.host.isolatedWaiters = true)
    (tr : Timed δ r entry units inspect h out) : Waiters.Reached δ h := by
  cases tr with
  | abrupt failed => exact Waiters.Trace.runtime iso failed .start
  | complete launched jobs observed =>
    exact Waiters.Trace.runtime iso observed
      (jobs.trace iso (Waiters.Trace.runtime iso launched .start))

def timedSearch (p : RealmLayout.Policies) (entry : JSString) (units : List UnitSource)
    (inspect : ObjectId → Program α) (parseBudget fuel jobLimit timerLimit : Nat) :
    Search (Timed (dispatch (RealmLayout.realm p) (host (RealmLayout.realm p) units))
      (RealmLayout.realm p) entry units inspect) := do
  let r := RealmLayout.realm p
  let localHost := host r units
  let δ := dispatch r localHost
  let frames : Frames δ := Runner.frames r localHost
  let init := withReader (startRealm r localHost fuel) (chartReader parseBudget)
  let started ← follow init fuel (fun _ => launch r entry units) frames
  match started with
  | ⟨_,.error _,next,failed⟩ => return ⟨_,_,next,.abrupt failed⟩
  | ⟨h,.ok (m,promise),s,beginProof⟩ =>
    let batch ← service frames r fuel jobLimit timerLimit s h
    let answer ← evaluateWith δ frames fuel batch.next batch.heap (observe r m promise inspect)
    return ⟨_,_,answer.next,.complete beginProof batch.proof answer.proof⟩

def runTimed (p : RealmLayout.Policies) (entry : JSString) (units : List UnitSource)
    (inspect : ObjectId → Program α) (parseBudget fuel jobLimit timerLimit : Nat) :=
  Waiters.checked (δ := dispatch (RealmLayout.realm p) (host (RealmLayout.realm p) units))
    (timedSearch p entry units inspect parseBudget fuel jobLimit timerLimit)
    (fun tr => tr.reached rfl)

theorem timed_sound {p : RealmLayout.Policies} {entry : JSString}
    {graph : List UnitSource} {inspect : ObjectId → Program α} {answer : α}
    (ok : normal (runTimed p entry graph inspect parseBudget fuel jobLimit timerLimit) = some answer) :
    let r := RealmLayout.realm p
    let δ := Runner.dispatch r (host r graph)
    ∃ m promise h last final,
      Runs δ empty (do initializeHostDefinedRealm r; launch r entry graph) h (.ok (m,promise)) ∧
      Service δ r h last ∧ last.contexts = [] ∧ last.promiseJobs = [] ∧ last.waitTimeouts = [] ∧
      Runs δ last (observe r m promise inspect) final (.ok answer) ∧
      Nonempty (Memory.ExecutionWitness (Waiters.execution r.agentSignifier final)) := by
  obtain ⟨final,trace,verified⟩ := normal_sound ok
  cases trace with
  | complete start jobs stop =>
    exact ⟨_,_,_,_,_,start,jobs,jobs.ends.1,jobs.ends.2.1,jobs.ends.2.2,stop,⟨verified.witness⟩⟩

end Ecma262.Runtime.Runner.Modules
