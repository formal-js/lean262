module

public import Ecma262.Runtime.WaitCorrespondence.Effects

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.WaitCorrespondence.Corresponds
open Memory Memory.Waiters

variable {E : Type} {x : Execution E} {wit : ExecutionWitness x}
  {platform : Platform} {runs : Nat → Option AgentRun}
  {joint : CompletedRuns wit platform runs} (c : Corresponds joint)
  {a n m : Nat} {e f : Entry}

def view (joint : CompletedRuns wit platform runs) (n : Nat) : State :=
  reindex joint.logs (wit.schedule.state n).cluster

/-- The step between projected cluster states is the agent's own
operational transition, with its actual clock sample, can-block setting,
result and index. Host-only entries do not change this index. -/
theorem projected_step (call : (c.queue a).performs n e) :
    Op.protocol a e.operation ∧
    Step a e.index (wit.schedule.canBlock a) (view joint n) e.operation
      (view joint (n+1)) e.answer e.emit := by
  have act := c.action call
  obtain ⟨run,live,⟨_,_,_,step⟩,_⟩ := c.actual call
  obtain ⟨sign,_,can⟩ := joint.settings a run live
  rw [sign,can,act.input,act.output] at step
  exact ⟨act.protocol,step⟩

private theorem trans {s t u : State} (left : Interleave a s t) (right : Interleave a t u) :
    Interleave a s u := by
  induction left with
  | refl => exact right
  | next other protocol step _ ih => exact .next other protocol step (ih right)

/-- Whenever the agent makes no progress along its own command list,
reconstruct its permitted interference entirely from other participating
agents' commands. No independent choices of keys, jobs or clock samples
are needed to explain the intervening states. -/
theorem interference (ordered : n ≤ m) (unchanged : (c.queue a).ordinal n = (c.queue a).ordinal m) :
    Interleave a (view joint n) (view joint m) := by
  induction ordered with
  | refl => exact .refl
  | @step k le ih =>
    have before := (c.queue a).monotone le
    have after := (c.queue a).monotone (Nat.le_succ k)
    apply trans (ih (by omega))
    by_cases same : (wit.schedule.state k).cluster = (wit.schedule.state (k+1)).cluster
    · unfold view
      rw [same]
      exact .refl
    obtain ⟨b,g,_,call,_⟩ := c.no_phantom same
    have other : b ≠ a := by
      rintro rfl
      have lt := call.strict (Nat.lt_succ_self k)
      omega
    obtain ⟨protocol,step⟩ := c.projected_step call
    exact .next other protocol step .refl

theorem first (call : (c.queue a).performs n e) (begin : (c.queue a).ordinal n = 0) :
    Interleave a {} e.before := by
  have prior := c.interference (a := a) (Nat.zero_le n) (by rw [begin]; simp [Queue.ordinal])
  rw [(c.action call).input]
  unfold view at prior
  rw [wit.schedule.start] at prior
  exact prior

theorem between (left : (c.queue a).performs n e) (right : (c.queue a).performs m f)
    (next : (c.queue a).ordinal m = (c.queue a).ordinal n + 1) :
    Interleave a e.after f.before := by
  have le : n+1 ≤ m := (Queue.ordered left right).mp (by omega)
  have inc : (c.queue a).ordinal (n+1) = (c.queue a).ordinal n + 1 := by
    have lt := left.strict (Nat.lt_succ_self n)
    rcases (c.queue a).advance n with eq|⟨eq,_⟩
    · exact False.elim (Nat.lt_irrefl _ (eq ▸ lt))
    · exact eq
  rw [(c.action left).output,(c.action right).input]
  exact c.interference le (inc.trans next.symm)

theorem access (left : (c.queue a).performs n e) (right : (c.queue a).performs m f)
    (next : (c.queue a).ordinal m = (c.queue a).ordinal n + 1) :
    Access false a f.operation e.after f.before :=
  .cluster rfl (c.between left right next)

end Ecma262.Runtime.WaitCorrespondence.Corresponds
