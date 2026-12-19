module

public import Ecma262.Runtime.WaitCorrespondence.Interference

@[expose] public section

namespace Ecma262.Runtime.WaitCorrespondence.Corresponds
open Memory Memory.Waiters

variable {E : Type} {x : Execution E} {wit : ExecutionWitness x}
  {platform : Platform} {runs : Nat → Option AgentRun}
  {joint : CompletedRuns wit platform runs} (c : Corresponds joint)

/-- The converse to synchronize. A Synchronize event in a completed
cluster is caused by an actual waiter action at that agent's projected
index. No schedule-only synchronization point can be introduced. -/
theorem caused {f : E} (sync : x.event f = .synchronize) :
    ∃ n e run, (c.queue (x.agent f)).performs n e ∧ e.emit = true ∧
      e.index = (project joint.logs (eventRef x f)).index ∧
      runs (x.agent f) = some run ∧ Invoked run.dispatch e := by
  obtain ⟨limit,mem⟩ := wit.history.covers f
  have seen := (wit.syncs limit (eventRef x f)).mpr ⟨f,mem,sync,rfl⟩
  clear mem
  induction limit with
  | zero => rw [wit.schedule.start] at seen; contradiction
  | succ n ih =>
    by_cases old : eventRef x f ∈ (wit.schedule.state n).cluster.syncs
    · exact ih old
    have changed : (wit.schedule.state n).cluster ≠ (wit.schedule.state (n+1)).cluster :=
      fun eq => old (eq.symm ▸ seen)
    obtain ⟨a,e,run,call,live,actual,_⟩ := c.no_phantom changed
    obtain ⟨i,_,step,loc⟩ := (c.action call).position
    obtain ⟨flag,ref⟩ := ((step.extension.syncs _).mp seen).resolve_left old
    have agent : x.agent f = a := congrArg Sync.agent ref
    exact ⟨n,e,run,agent.symm ▸ call,flag,by rw [ref,loc],agent.symm ▸ live,actual⟩

end Ecma262.Runtime.WaitCorrespondence.Corresponds
