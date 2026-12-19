module

public import Ecma262.Runtime.WaitDelivery.Queues

@[expose] public section

namespace Ecma262.Runtime.WaitDelivery.Input
open Memory JobSchedule
open AsyncFromSyncAudit (Cap)
open PromiseAudit PromiseAudit.States
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable (x : Input)

theorem resolution (valid : x.Valid) :
    AtomicWait.RunResolveInAgentJob ((env x.realm).dispatch x.target) x.inbox x.cap .ok x.final ∧
    RunJobAt (env x.realm) x.target x.inbox x.post.job
      (prepared x.realm x.picked) x.result x.final ∧
    x.final.objects x.cap.promise = some (plain x.realm (.fulfilled (.string (lit "ok")))) ∧
    Spent x.final x.id ∧ x.final.waiters.jobs x.target = [] := by
  have awake := released_idle (a := x.target) (i := x.index) (k := x.key) (cap := x.cap) x.target
  have jobs : x.inbox.waiters.jobs x.target = [(x.cap,.ok)] :=
    (released_jobs _).trans (ite_eq_left rfl)
  exact delivery (h := x.inbox) (left := []) (right := []) (out := .ok) valid.2.1 awake.1 awake.2
    jobs (valid.1.keep ⟨fun _ _ e => e,fun _ _ e => e⟩)

theorem notify_delivery : x.trace.delivers (env x.realm) 1 first x.launch := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_⟩
  · intro _ eq; cases eq
  · intro _ eq; cases eq
  change RunJobAt _ (x.target+1) (x.heap 1 (x.target+1)) _ (x.heap 2 (x.target+1))
    (x.heap 4 (x.target+1)) (x.heap 5 (x.target+1))
  simp only [heap,ite_true,ite_eq_right (Nat.succ_ne_self x.target)]
  exact sender_run x.realm x.target x.index x.key x.cap

theorem owner_delivery (valid : x.Valid) :
    x.trace.delivers (env x.realm) 6 second x.post := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_⟩
  · intro _ eq; cases eq
  · intro _ eq; cases eq
  change RunJobAt _ x.target (x.heap 6 x.target) _ (x.heap 7 x.target)
    (x.heap 8 x.target) (x.heap 9 x.target)
  simp only [heap,ite_true]
  exact (x.resolution valid).2.1

/-- Every queued occurrence, including the foreign wake-up, is launched
exactly once. This execution also satisfies the concrete heap projections
for all agents at every position, including invocation interiors. -/
theorem schedule (valid : x.Valid) : RunJobs (env x.realm) x.trace := by
  constructor
  · exact fun _ _ => Nat.le_refl _
  · intro i e post
    rcases x.issued.mp post with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨local_agent ..,local_agent ..,⟨(fun _ eq => by cases eq),trivial⟩⟩
    · exact ⟨local_agent ..,local_agent ..,⟨(fun _ eq => by cases eq),Nat.succ_ne_self _⟩⟩
  · intro i e post
    rcases x.issued.mp post with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨1,first,rfl,rfl⟩
    · exact ⟨6,second,rfl,rfl⟩
  · intro n m d f before after same
    rcases x.begins.mp before with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases x.begins.mp after with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | rfl | cases same
  · intro n d start
    rcases x.begins.mp start with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨x.launch,rfl,x.notify_delivery⟩
    · exact ⟨x.post,rfl,x.owner_delivery valid⟩
  · intro n m d f e g a b _ lt
    rcases x.starts.mp a with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      rcases x.starts.mp b with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> first | decide | omega
  · intro n m d f e g a _ _ promise
    rcases x.starts.mp a with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> cases promise
  · exact fun n a _ => x.agrees valid n a

/-- The same captured payload crosses the two runtime boundaries.
The owner lookup already succeeds at issue time, not merely at dequeue. -/
theorem connection (valid : x.Valid) :
    x.trace.issued 3 = some x.post ∧
    Executes ((env x.realm).dispatch (x.target+1)) (x.trace.heap 3 (x.target+1))
      (.waiter (.notify x.key (record x.target x.cap)))
      (prepared (home x.realm (x.target+1)) (postedHeap x.target x.index x.key x.cap))
      (.ok (.enqueue x.target x.cap .ok)) ∧
    Runs ((env x.realm).dispatch x.target) (x.trace.heap 3 x.target)
      (getFunctionRealm x.realm x.cap.resolve) (x.trace.heap 3 x.target) (.ok x.realm) ∧
    x.trace.begins 6 = some second ∧
    AtomicWait.RunResolveInAgentJob ((env x.realm).dispatch x.target)
      (x.trace.heap 6 x.target) x.cap .ok (x.trace.heap 9 x.target) := by
  refine ⟨rfl,?_,?_,rfl,?_⟩
  · simp only [trace,heap,ite_true,ite_eq_right (Nat.succ_ne_self x.target)]
    exact enqueue x.realm x.target x.index x.key x.cap
  · simp only [trace,heap,ite_true]
    obtain ⟨c,found,_,realm,_⟩ := valid.1.pair.resolve.live
    exact CollectionInstances.realm_of _ _ found realm
  · simp only [trace,heap,ite_true]
    exact (x.resolution valid).1

end Ecma262.Runtime.WaitDelivery.Input
