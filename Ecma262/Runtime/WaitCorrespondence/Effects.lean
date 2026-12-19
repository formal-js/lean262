module

public import Ecma262.Runtime.WaitCorrespondence.Schedule

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.WaitCorrespondence
open Memory Memory.Waiters

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {E : Type} {x : Execution E} {wit : ExecutionWitness x}
  {platform : Platform} {runs : Nat → Option AgentRun}
  {logs : Nat → List MemoryEntry} {index : Nat → Nat → Prop}
  {canBlock : Nat → Bool} {clock : Nat → Int} {s t : Scheduled} {todo more : Remaining}
  {e : Entry} {a i n : Nat} {k : Memory.Waiters.Key}

theorem Advance.change (go : Advance logs index canBlock clock s todo t more)
    (changed : s.cluster ≠ t.cluster) : ∃ b entry, todo b = entry :: more b := by
  cases go with
  | idle | contention => contradiction
  | @run b _ _ _ _ _ _ _ _ _ _ _ _ front => exact ⟨b,_,by simp only; exact front⟩

theorem Advance.grant (go : Advance logs index canBlock clock s todo t more)
    (waiting : s.waiting a = some k) :
    (t.waiting a = some k ∧ more a = todo a) ∨
    ∃ e, todo a = e :: more a ∧ e.operation.acquires = some k ∧ t.waiting a = none := by
  cases go with
  | idle => exact .inl ⟨waiting,rfl⟩
  | @contention b _ _ _ _ free _ _ _ _ _ _ =>
    have ne : a ≠ b := by rintro rfl; rw [waiting] at free; contradiction
    exact .inl ⟨by simp [State.modify,ne,waiting],rfl⟩
  | @run b _ _ _ _ _ _ _ allowed _ _ _ _ front =>
    by_cases eq : a = b
    · subst b
      rcases allowed with none|⟨_,prev,acquires⟩
      · rw [waiting] at none; contradiction
      cases Option.some.inj (prev.symm.trans waiting)
      exact .inr ⟨_,by simp only; exact front,acquires,by simp [State.modify]⟩
    · exact .inl ⟨by simp [State.modify,eq,waiting],by simp [eq]⟩

private theorem acquire {α : Type} {op : Op α} {out : α} {s t : State} {flag can}
    (step : Step a i can s op t out flag) (key : op.acquires = some k) {prev : Sync}
    (last : (s.lists k).mostRecentLeaveEvent = some prev) :
    flag = true ∧ (prev,⟨a,i⟩) ∈ t.edges := by
  cases step <;> try contradiction
  all_goals
    cases Option.some.inj key
    simp [State.enterCriticalSection,State.resume,State.setSleep,last]

namespace Corresponds
variable {joint : CompletedRuns wit platform runs} (c : Corresponds joint)

/-- Even a change with no synchronization event (enqueueing, waking,
removing records, and so on) requires an actual participating command. -/
theorem no_phantom (changed : (wit.schedule.state n).cluster ≠ (wit.schedule.state (n+1)).cluster) :
    ∃ a e run, (c.queue a).performs n e ∧ runs a = some run ∧ Invoked run.dispatch e ∧
      (c.pending 0 a)[(c.queue a).ordinal n]? = some e := by
  obtain ⟨a,e,took⟩ := (c.step n).change changed
  obtain ⟨run,live,actual,idx⟩ := c.actual (a := a) (e := e) (n := n) took
  exact ⟨a,e,run,took,live,actual,idx⟩

/-- Fairness concerns precisely the recorded acquisition, including
re-entry on a wake. It cannot be discharged by moving unrelated agents
or by clearing the invocation without running it. -/
theorem eventually_acquires (waiting : (wit.schedule.state n).waiting a = some k) :
    ∃ m e, n ≤ m ∧ (c.queue a).performs m e ∧ e.operation.acquires = some k ∧
      c.pending n a = e :: c.pending (m+1) a ∧ (wit.schedule.state (m+1)).waiting a = none := by
  obtain ⟨limit,lt,clear⟩ := wit.schedule.fair _ _ _ waiting
  have grant : ∀ d, (wit.schedule.state (n+d)).waiting a = none →
      ∃ m e, n ≤ m ∧ (c.queue a).performs m e ∧ e.operation.acquires = some k ∧
        c.pending n a = e :: c.pending (m+1) a ∧ (wit.schedule.state (m+1)).waiting a = none := by
    clear lt clear limit
    intro d
    induction d generalizing n with
    | zero => simp [waiting]
    | succ d ih =>
      intro finish
      rcases (c.step n).grant waiting with ⟨next,same⟩|⟨e,act,key,done⟩
      · obtain ⟨m,e,le,p,key,eq,ok⟩ := ih next (by rwa [show n+1+d = n+d.succ by omega])
        exact ⟨m,e,by omega,p,key,same.symm.trans eq,ok⟩
      · exact ⟨n,e,Nat.le_refl _,act,key,act,done⟩
  exact grant (limit-n) (by rwa [Nat.add_sub_of_le (Nat.le_of_lt lt)])

theorem synchronize (call : (c.queue a).performs n e) (flag : e.emit = true) :
    ∃ f, x.agent f = a ∧ x.event f = .synchronize ∧
      (project joint.logs (eventRef x f)).index = e.index ∧
      (wit.history.atTime (n+1)).eventSet f := by
  obtain ⟨i,_,step,pos⟩ := (c.action call).position
  have sync := (step.extension.syncs ⟨a,i⟩).mpr (.inr ⟨flag,rfl⟩)
  obtain ⟨f,mem,ev,eq⟩ := (wit.syncs (n+1) _).mp sync
  exact ⟨f,congrArg Sync.agent eq,ev,by rw [eq,pos],mem⟩

/-- An actual acquisition which sees a previous release gives a
synchronizes-with pair at the full (host-inclusive) occurrence references. -/
theorem release_acquire (call : (c.queue a).performs n e)
    (key : e.operation.acquires = some k) {prev : Sync}
    (last : (e.before.lists k).mostRecentLeaveEvent = some prev) :
    e.emit = true ∧ ∃ p q, project joint.logs (eventRef x p) = prev ∧
      x.agent q = a ∧ (project joint.logs (eventRef x q)).index = e.index ∧
      x.agentSync p q ∧ x.hb p q := by
  have op := c.action call
  obtain ⟨i,_,step,pos⟩ := op.position
  rw [op.input] at last
  obtain ⟨ref,release,eq⟩ := Option.map_eq_some_iff.mp last
  obtain ⟨flag,pair⟩ := acquire step key release
  obtain ⟨p,q,sync,refs⟩ := (wit.edges (n+1) (ref,⟨a,i⟩)).mp pair
  obtain ⟨l,r⟩ := Prod.mk.inj refs
  have yes := (wit.history.pairs p q).mpr ⟨n+1,sync⟩
  exact ⟨flag,p,q,by rw [l,eq],congrArg Sync.agent r,by rw [r,pos],yes,
    .edge (.inr (.inl (.inr (.inl yes))))⟩

end Corresponds
end Ecma262.Runtime.WaitCorrespondence
