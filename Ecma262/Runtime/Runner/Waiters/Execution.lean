module

public import Ecma262.Runtime.Runner.Certified
public import Ecma262.Memory.Sequential.Ordered

@[expose] public section

namespace Ecma262.Runtime.Runner.Waiters
open Memory

/-- Interpret the final waiter cluster's edges at the actual log
occurrences. The execution type requires both endpoints to be
Synchronize events. Agreement with the complete sequence of cluster
states is a separate Timeline obligation. -/
def execution (a : Nat) (h : Heap) : Execution (Fin h.memoryEvents.length) :=
  let x := Single.execution a h
  {x with
    agentSync := fun e f =>
      (Memory.Waiters.eventRef x e,Memory.Waiters.eventRef x f) ∈ h.waiters.edges ∧
        e < f ∧ x.event e = .synchronize ∧ x.event f = .synchronize
    syncTypes := fun _ _ sync => sync.2.2}

theorem ordered (a : Nat) (h : Heap) :
    Sequential.Ordered (Single.execution a h) (execution a h) :=
  (Single.one a h).ordered rfl rfl rfl rfl rfl rfl (fun _ _ sync => sync.2.1)

theorem valid_iff (a : Nat) (h : Heap) :
    (execution a h).Valid ↔ (Single.execution a h).Valid :=
  (ordered a h).valid_iff

theorem hostSpecific (a : Nat) (h : Heap) : (execution a h).hostSpecific :=
  fun _ _ sync => False.elim sync

/-- The synchronization pairs alter neither the event log nor any
choice made at a read. Reuse the single-agent bounds and ownership
proofs and discharge growth observations for the new execution. -/
theorem joint {δ : Dispatch} {p : Program α} {final : Heap} {out : Outcome α}
    (run : Runs δ empty p final out) (valid : (execution δ.host.agentSignifier final).Valid)
    (standard : final.growthCalls = []) (bounds : Single.Bounded final) :
    ValidRuns (execution δ.host.agentSignifier final) (Single.runs (Single.pack run)) := by
  have base := Single.validRuns (Single.pack run) ((valid_iff _ _).mp valid) standard bounds
  refine ⟨⟨base.generated.emitted,base.generated.covered⟩,valid,Growth.noHooks _ valid ?_,
    base.uniqueCreator,base.capacities,base.bounds⟩
  intro a s found
  cases ((Single.runs_iff ..).mp found).2
  exact standard

end Ecma262.Runtime.Runner.Waiters
