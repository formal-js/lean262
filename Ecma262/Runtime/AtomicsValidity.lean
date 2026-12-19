module

public import Ecma262.Runtime.AtomicsValidity.Modify
public import Ecma262.Runtime.AtomicsValidity.Wait

@[expose] public section

namespace Ecma262.Runtime.AtomicsValidity
open Memory

variable {E : Type} {x : Execution E} {wit : ExecutionWitness x}
  {platform : Platform} {runs : Nat → Option AgentRun}
  {joint : CompletedRuns wit platform runs} {a i j : Nat} {r : Region}
  {bs payload : Bytes} {m : MemoryEntry} {e : E}

/-- If the byte sources of a completed SC load are all equal-range
non-tearing writers and one is the indicated store, that store supplies
the entire load. This formulation allows other unrelated operations and
host events anywhere in the execution. -/
theorem Read.from_store (read : Read joint a i m e r bs) {agent : Nat} {w : E}
    (store : At joint agent j ⟨.write r .sc true payload,[]⟩ w)
    (source : w ∈ x.sources e) (width : payload.length = r.size)
    (same : ∀ f ∈ x.sources e, (x.event f).region = some r ∧ (x.event f).noTear) :
    bs = payload ∧ x.hb w e ∧
    ∀ mo, x.memoryOrder mo → mo w e ∧ ∀ v, (x.event v).writes → (x.event v).sc →
      (x.event v).region = some r → ¬ (mo w v ∧ mo v e) := by
  have range : (x.event w).region = some r := by rw [store.entry.1]; rfl
  have writes : x.readsFrom e w := ⟨read.reads,source,by simp [Execution.shared,range]⟩
  have all (f) (mem : f ∈ x.sources e) : f = w := by
    obtain ⟨region,nt⟩ := same f mem
    exact read.no_tear ⟨read.reads,mem,by simp [Execution.shared,region]⟩ region nt
      writes range (by rw [store.entry.1]; trivial)
  have produced : x.produced w = payload := MemoryStability.produced store.entry
  rw [← read.chosen]
  exact ⟨(Execution.full_copy wit.valid read.reads read.region all range
    (produced.symm ▸ width)).trans produced,
    (read.sc_source writes range (by rw [store.entry.1]; trivial)).2⟩

end Ecma262.Runtime.AtomicsValidity
