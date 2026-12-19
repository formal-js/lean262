module

public import Ecma262.Runtime.WaitDelivery.Construction

@[expose] public section

namespace Ecma262.Runtime.WaitDelivery
open Memory PromiseAudit.States JobSchedule
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Input
variable (x : Input)

/-- Even inside job invocations, the projections for both participants
agree on the shared waiter list, locks, synchronization edges and jobs.
The ordinary objects and the memory-event logs are agent-local. -/
theorem shared (ok : x.Valid) (n : Nat) :
    (x.trace.heap n x.target).waiters = (x.trace.heap n (x.target+1)).waiters := by
  simp only [trace,heap,ite_true,ite_eq_right (Nat.succ_ne_self x.target)]
  have initial : x.ownerHeap.waiters = x.source.waiters := ok.2.2.2.2.2
  match n with
  | 0 | 1 | 2 => exact initial
  | 3 | 4 | 5 | 6 | 7 | 8 => rfl
  | n+9 =>
    have a : ¬n+9 ≤ 2 := by omega
    have b : ¬n+9 = 3 := by omega
    have c : ¬n+9 ≤ 6 := by omega
    have d : ¬n+9 = 7 := by omega
    have e : ¬n+9 = 8 := by omega
    have f : ¬n+9 ≤ 1 := by omega
    have g : ¬n+9 = 2 := by omega
    have h : ¬n+9 = 4 := by omega
    simp only [ownerAt,senderAt,a,b,c,d,e,f,g,h,ite_false]
    rfl

/-- Deferring the delivery to the owner gives a real cluster interference
step, with exactly the release-to-acquisition edge for this location. -/
theorem transfer (ok : x.Valid) :
    Waiters.Interleave x.target x.ownerHeap.waiters x.inbox.waiters ∧
    x.inbox.waiters.syncs = [⟨x.target,x.index⟩,⟨x.target+1,0⟩,⟨x.target+1,1⟩] ∧
    x.inbox.waiters.edges = [(⟨x.target,x.index⟩,⟨x.target+1,0⟩)] := by
  rw [ok.2.2.2.2.2]
  exact ⟨interleave x.target x.index x.key x.cap,synchronization⟩

structure Delivered : Prop where
  valid : x.Valid
  schedule : RunJobs (env x.realm) x.trace
  same : ∀ n, (x.trace.heap n x.target).waiters = (x.trace.heap n (x.target+1)).waiters
  foreign : Waiters.Interleave x.target x.ownerHeap.waiters x.inbox.waiters
  issued : x.trace.issued 3 = some x.post
  notified : Executes ((env x.realm).dispatch (x.target+1)) (x.trace.heap 3 (x.target+1))
    (.waiter (.notify x.key (record x.target x.cap)))
    (prepared (home x.realm (x.target+1)) (postedHeap x.target x.index x.key x.cap))
    (.ok (.enqueue x.target x.cap .ok))
  owner : Runs ((env x.realm).dispatch x.target) (x.trace.heap 3 x.target)
    (getFunctionRealm x.realm x.cap.resolve) (x.trace.heap 3 x.target) (.ok x.realm)
  selected : x.trace.begins 6 = some second
  resolve : AtomicWait.RunResolveInAgentJob ((env x.realm).dispatch x.target)
    (x.trace.heap 6 x.target) x.cap .ok (x.trace.heap 9 x.target)
  fulfilled : x.final.objects x.cap.promise = some (plain x.realm (.fulfilled (.string (lit "ok"))))
  spent : Spent x.final x.id
  drained : x.final.waiters.jobs x.target = []

theorem delivered (ok : x.Valid) : x.Delivered := by
  obtain ⟨issue,notify,lookup,beginJob,resolve⟩ := x.connection ok
  exact ⟨ok,x.schedule ok,x.shared ok,(x.transfer ok).1,issue,notify,lookup,beginJob,resolve,
    (x.resolution ok).2.2.1,(x.resolution ok).2.2.2.1,(x.resolution ok).2.2.2.2⟩

end Input

/-- A concrete instance, from a fresh Promise installation and a
zero-initialized shared location through two real Job invocations.
This concerns host scheduling and local execution. A whole-program
memory-model witness is a separate obligation. -/
theorem example_run (p : RealmLayout.Policies) (base : Nat) :
    let r := RealmLayout.realm p base
    ∃ s, Stages r s ∧ (start r s).Delivered := by
  obtain ⟨s,stages,ok⟩ := construct p base
  exact ⟨s,stages,Input.delivered _ ok⟩

end Ecma262.Runtime.WaitDelivery
