module

public import Ecma262.Runtime.WaitDelivery.Trace

@[expose] public section

namespace Ecma262.Runtime.WaitDelivery.Input
open Memory
open JobSchedule (Trace Job Delivery)
set_option maxRecDepth 8192
set_option maxHeartbeats 250000

variable (x : Input)

def clear (h : Heap) :=
  h.promiseJobs = [] ∧ h.waitTimeouts = [] ∧ h.cleanupJobs = []

theorem other_jobs (valid : x.Valid) (n a : Nat) : clear (x.heap n a) := by
  have base : clear x.ownerHeap :=
    ⟨valid.2.2.1,valid.2.2.2.1,valid.2.2.2.2.1⟩
  rw [heap]
  split
  · rw [ownerAt]
    repeat' split
    all_goals simp only [clear,final,result,settled,PromiseAudit.States.delivered,
      Bool.false_eq_true,ite_false,Heap.set,PromiseAudit.store,prepared,picked,pop,inbox,sharing,
      base.1,base.2.1,base.2.2,and_self]
  split
  · rw [senderAt]
    repeat' split
    all_goals exact ⟨rfl,rfl,rfl⟩
  exact ⟨rfl,rfl,rfl⟩

theorem before (a : Nat) : x.atIssue.waiters.jobs a = [] := by
  simp only [atIssue,removedHeap,removed,acquired_eq]
  rfl

theorem after_jobs (a : Nat) : x.final.waiters.jobs a = [] := by
  change (if a = x.target then [] else x.sent.waiters.jobs a) = []
  have sentJobs : x.sent.waiters.jobs a = if a = x.target then [(x.cap,.ok)] else [] :=
    released_jobs a
  rw [sentJobs]
  split <;> rfl

theorem queue (valid : x.Valid) (n a : Nat) :
    (x.heap n a).waiters.jobs a =
      if a = x.target ∧ 3 < n ∧ n ≤ 6 then [(x.cap,.ok)] else [] := by
  rw [heap]
  split
  · rename_i same
    subst a
    rw [ownerAt]
    split
    · rw [valid.2.2.2.2.2,ite_eq_right (by omega)]
      rfl
    split
    · change x.atIssue.waiters.jobs _ = _
      rw [x.before,ite_eq_right (by omega)]
    split
    · rw [ite_eq_left (by omega)]
      exact (released_jobs _).trans (ite_eq_left rfl)
    rw [ite_eq_right (show ¬ (x.target = x.target ∧ 3 < n ∧ n ≤ 6) by omega)]
    split
    · exact x.after_jobs _
    split <;> exact x.after_jobs _
  rename_i other
  rw [ite_eq_right (show ¬ (a = x.target ∧ 3 < n ∧ n ≤ 6) from fun p => other p.1)]
  split
  · rw [senderAt]
    have sentJobs : x.sent.waiters.jobs a = [] :=
      (released_jobs a).trans (ite_eq_right other)
    split
    · rfl
    split
    · rfl
    split
    · exact x.before _
    split
    · exact sentJobs
    split
    · exact sentJobs
    exact x.after_jobs _
  rfl

theorem agrees (valid : x.Valid) (n a : Nat) : x.trace.agrees n a := by
  obtain ⟨ps,ts,cs⟩ := x.other_jobs valid n a
  rw [Trace.agrees]
  simp only [x.projected n a Job.promiseEntry rfl,x.projected n a Job.timeoutEntry rfl,
    x.projected n a Job.cleanupEntry rfl,x.projected n a Job.resolveEntry rfl]
  change (x.heap n a).promiseJobs = _ ∧ (x.heap n a).waitTimeouts = _ ∧
    (x.heap n a).cleanupJobs = _ ∧ (x.heap n a).waiters.jobs a = _
  rw [ps,ts,cs,x.queue valid n a]
  split <;> exact ⟨rfl,rfl,rfl,rfl⟩

end Ecma262.Runtime.WaitDelivery.Input
