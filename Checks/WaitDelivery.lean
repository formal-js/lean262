import Ecma262.Runtime.WaitDelivery

namespace Checks.WaitDelivery
open Ecma262 Ecma262.Memory Ecma262.Runtime Ecma262.Runtime.WaitDelivery
open JobSchedule PromiseAudit.States

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- Even a stale timer, whose body need not resolve anything, must
execute in the owner agent. -/
theorem wrong_timer (δ : Dispatch) (job : ScheduledWaitTimeout)
    (foreign : job.realm.agentSignifier ≠ δ.host.agentSignifier) (h z : Heap) (elapsed : Waiters.Time) :
    ¬ AtomicWait.RunTimeoutJob δ h job elapsed z := by
  intro run
  cases run
  exact foreign (by assumption)

/-- Own-agent dequeue is essential independently of the host queue
contents. A malformed queue cannot authorize invoking a foreign resolver. -/
theorem wrong_resolver {r : Realm} {h z : Heap} {cap : PromiseCapability} {c : Cell}
    {δ : Dispatch} {w : Waiters.Result} (found : h.objects cap.resolve = some c)
    (realm : c.realm = some r) (foreign : r.agentSignifier ≠ δ.host.agentSignifier) :
    ¬ AtomicWait.RunResolveInAgentJob δ h cap w z := by
  intro run
  cases run with
  | run idle selected owner home _ target _ _ =>
    rw [AtomicsAudit.stable selected,found] at owner
    cases owner
    rw [realm] at home
    cases home
    exact foreign target

/-- Starting from the actual Promise installation: registered result
object, the three synchronization events, one issue, a unique start,
and the settled promise in the owner's heap. -/
theorem zero_to_ok (p : RealmLayout.Policies) (base : Nat) :
    let r := RealmLayout.realm p base
    ∃ s : RealmStages.State,
      let x := start r s
      Stages r s ∧ x.Delivered ∧
      x.inbox.waiters.edges = [(⟨x.target,5⟩,⟨x.target+1,0⟩)] ∧
      x.inbox.waiters.syncs = [⟨x.target,5⟩,⟨x.target+1,0⟩,⟨x.target+1,1⟩] ∧
      (x.trace.heap 3 (x.target+1)).objects x.cap.resolve = none ∧
      (∀ n d, x.trace.begins n = some d → d.ticket = 3 → n = 6) ∧
      (x.trace.heap 9 x.target).objects x.cap.promise =
        some (plain r (.fulfilled (.string (lit "ok")))) := by
  intro r
  obtain ⟨s,steps,ok⟩ := example_run p base
  let x := start r s
  have idx : x.index = 5 := steps.2.2.2.2.2
  obtain ⟨_,sync,edges⟩ := x.transfer ok.valid
  rw [idx] at sync edges
  refine ⟨s,steps,ok,edges,sync,?_,?_,?_⟩
  · change (x.heap 3 (x.target+1)).objects x.cap.resolve = none
    simp only [Input.heap,ite_true,ite_eq_right (Nat.succ_ne_self x.target)]
    rfl
  · intro n d step same
    exact ok.schedule.once n 6 d Input.second step ok.selected same
  · change (x.heap 9 x.target).objects x.cap.promise = _
    simp only [Input.heap,ite_true]
    exact ok.fulfilled

end Checks.WaitDelivery
