module

public import Ecma262.Memory.Sequential.Order

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Memory.Sequential
open Execution

/-- Synchronization edges already implied by agent-order do not change
validity. The event records themselves, including every synchronizing
occurrence and every chosen RMW read, must be preserved. -/
structure Ordered {E : Type} (x y : Execution E) : Prop where
  event : y.event = x.event
  agent : y.agent = x.agent
  index : y.index = x.index
  hostSync : y.hostSync = x.hostSync
  sources : y.sources = x.sources
  chosen : y.chosen = x.chosen
  left : ∀ i j, x.agentSync i j → x.agentOrder i j
  right : ∀ i j, y.agentSync i j → y.agentOrder i j

namespace Ordered
variable {E : Type} {x y : Execution E}

theorem symm (same : Ordered x y) : Ordered y x :=
  ⟨same.event.symm,same.agent.symm,same.index.symm,same.hostSync.symm,
    same.sources.symm,same.chosen.symm,same.right,same.left⟩

theorem agent_order (same : Ordered x y) : y.agentOrder = x.agentOrder := by
  funext a b
  simp only [agentOrder,same.agent,same.index]

theorem read_from (same : Ordered x y) : y.readsFrom = x.readsFrom := by
  funext a b
  simp only [readsFrom,shared,same.event,same.sources]

theorem ranges (same : Ordered x y) : y.equalRange = x.equalRange := by
  funext a b
  simp only [equalRange,same.event]

private theorem edge_of (same : Ordered x y) (e : y.edge a b) : x.edge a b := by
  rcases e with ao|sc|init
  · exact .inl (same.agent_order ▸ ao)
  · rcases sc with read|sync|host
    · rw [same.read_from,same.event,same.ranges] at read
      exact .inr (.inl (.inl read))
    · have before := same.right _ _ sync
      rw [same.agent_order] at before
      exact .inl before
    · rw [same.hostSync] at host
      exact .inr (.inl (.inr (.inr host)))
  · exact .inr (.inr (by simpa only [overlapping,same.event] using init))

theorem edges (same : Ordered x y) : y.edge = x.edge := by
  funext a b
  exact propext ⟨same.edge_of,same.symm.edge_of⟩

theorem happens_before (same : Ordered x y) : y.hb = x.hb := by
  rw [hb,hb,same.edges]

/-- MemoryOrder also consults SynchronizesWith directly for a contributing
write and its read. Such a pair cannot be an [[AgentSynchronizesWith]]
pair, whose endpoints must both be Synchronize events. -/
private theorem sync_of (same : Ordered x y) (src : y.readsFrom b a)
    (sync : y.synchronizes a b) : x.synchronizes a b := by
  rcases sync with read|sync|host
  · rw [same.read_from,same.event,same.ranges] at read
    exact .inl read
  · have reads := src.1
    rw [(y.syncTypes _ _ sync).2] at reads
    exact False.elim reads
  · rw [same.hostSync] at host
    exact .inr (.inr host)

theorem synchronizes_read (same : Ordered x y) (src : x.readsFrom b a) :
    y.synchronizes a b ↔ x.synchronizes a b :=
  ⟨same.sync_of (by rw [same.read_from]; exact src),same.symm.sync_of src⟩

theorem memory_order (same : Ordered x y) (mo : Rel E) :
    y.memoryOrder mo ↔ x.memoryOrder mo := by
  simp only [memoryOrder,same.happens_before,same.read_from,same.event,same.ranges]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr _ Iff.rfl
  apply forall_congr'
  intro a
  apply forall_congr'
  intro w
  apply forall_congr'
  intro src
  rw [same.synchronizes_read src]

/-- Compose is inductive and explicitly indexed by an execution.
Preserve the entire derivation, including recursively composed RMW inputs. -/
private theorem compose_of (same : Ordered x y) (deriv : y.Compose i ws bs) :
    x.Compose i ws bs := by
  induction deriv with
  | nil => exact .nil
  | write hw atByte _ tail =>
    rw [same.event] at hw
    exact .write hw atByte tail
  | rmw hw _ atByte _ old tail =>
    rw [same.event] at hw
    rw [same.sources] at old
    exact .rmw hw old atByte tail

theorem compose (same : Ordered x y) : y.Compose = x.Compose := by
  funext i ws bs
  exact propext ⟨same.compose_of,same.symm.compose_of⟩

theorem valid (same : Ordered x y) (v : x.Valid) : y.Valid where
  sourcesOk := by simpa only [validSources,same.event,same.sources] using v.sourcesOk
  hostOk := by
    simpa only [validHost,same.hostSync,same.agent_order,hostSet,shared,same.event] using v.hostOk
  order := by rw [same.happens_before]; exact v.order
  chosenOk := by
    simpa only [validChosen,valueOfRead,same.event,same.sources,same.chosen,same.compose]
      using v.chosenOk
  coherence := by
    simpa only [coherent,same.event,same.sources,same.happens_before] using v.coherence
  tear := by simpa only [tearFree,same.event,same.read_from,same.ranges] using v.tear
  sequential := by
    obtain ⟨mo,ok⟩ := v.sequential
    exact ⟨mo,(same.memory_order mo).mpr ok⟩

theorem valid_iff (same : Ordered x y) : y.Valid ↔ x.Valid :=
  ⟨same.symm.valid,same.valid⟩

end Ordered

namespace Local
variable {n : Nat} {x y : Execution (Fin n)} (one : Local x)
    (event : y.event = x.event) (agent : y.agent = x.agent) (index : y.index = x.index)
    (hostSync : y.hostSync = x.hostSync) (sources : y.sources = x.sources)
    (chosen : y.chosen = x.chosen) (forward : ∀ i j, y.agentSync i j → i < j)

include one event agent index hostSync sources chosen forward

theorem ordered : Ordered x y := by
  refine ⟨event,agent,index,hostSync,sources,chosen,
    fun i j sync => False.elim (one.agentSync i j sync),?_⟩
  intro i j sync
  rw [agentOrder,agent,index]
  exact one.before (forward _ _ sync)

theorem ordered_hb : y.hb = x.hb :=
  (one.ordered event agent index hostSync sources chosen forward).happens_before

theorem ordered_iff : y.Valid ↔ x.Valid :=
  (one.ordered event agent index hostSync sources chosen forward).valid_iff

end Local
end Ecma262.Memory.Sequential
