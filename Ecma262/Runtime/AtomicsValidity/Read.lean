module

public import Ecma262.Runtime.AtomicsValidity.Position

@[expose] public section

namespace Ecma262.Runtime.AtomicsValidity
open Memory MemoryStability
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {E : Type} {x : Execution E} {e w f : E} {wit : ExecutionWitness x}
  {platform : Platform} {runs : Nat → Option AgentRun} {δ : Dispatch}
  {joint : CompletedRuns wit platform runs} {h final : Heap} {a i : Nat}
  {m : MemoryEntry} {r : Region} {bs payload : Bytes} {op : ModifyBytes}

/-- A successful read in the completed run, including the read half of
an RMW. The index is in the real program log, before host insertion. -/
structure Read (joint : CompletedRuns wit platform runs) (a i : Nat) (m : MemoryEntry)
    (e : E) (r : Region) (bs : Bytes) : Prop extends
    At joint a i m e, AtomicModification.Read x e r bs where
  aligned : r.start % r.size = 0
  recorded : ∃ t, (wit.history.atTime t).hasChoice e bs

theorem At.read (point : At joint a i m e) (reads : m.event.reads) (sc : m.event.sc)
    (nt : m.event.noTear) (region : m.event.region = some r) :
    Read joint a i m e r m.chosen := by
  have rd := point.entry.1.symm ▸ reads
  have range := point.entry.1.symm ▸ region
  have whole := point.entry.1.symm ▸ nt
  have val := point.entry.2 reads
  obtain ⟨_,_,reg,compose⟩ := wit.valid.chosenOk e rd
  cases Option.some.inj (reg.symm.trans range)
  obtain ⟨t,inHistory⟩ := wit.history.covers e
  exact ⟨point,⟨rd,point.entry.1.symm ▸ sc,whole,range,val,val ▸ compose⟩,
    wit.aligned e _ range rd whole,t,(wit.history.choices ..).mpr ⟨inHistory,rd,val.symm⟩⟩

theorem Read.stable (read : Read joint a i m e r bs) :
    ∃ t, ∀ u ≥ t, ∀ cs, ((wit.history.atTime u).hasChoice e cs ↔ cs = bs) ∧
      (x.valueOfRead e cs ↔ cs = bs) := by
  obtain ⟨t,choice⟩ := read.recorded
  exact ⟨t,fun _ le _ => MemoryStability.stable wit.valid choice le⟩

/-- For each returned byte the source is an actual operational writer,
possibly another agent's RMW. The source cannot be from the future in
happens-before, or be hidden by an intervening happens-before write.
The draft uses integer byte indices in this condition. -/
theorem Read.origin (read : Read joint a i m e r bs) (j : Nat) (lt : j < r.size) :
    ∃ w s run writer, (x.sources e)[j]? = some w ∧ w ≠ e ∧ x.readsFrom e w ∧
      runs (x.agent w) = some run ∧
      run.finish.memoryEvents[position joint w]? = some writer ∧
      writer.matchesEvent x w ∧ writer.event.writes ∧ writer.event.region = some s ∧
      s.contains (r.start+j) ∧ bs[j]? = (MemoryStability.payload writer)[r.start+j-s.start]? ∧
      ¬ x.hb e w ∧ ¬ ∃ v p, (x.event v).writes ∧ (x.event v).region = some p ∧
        p.contains (r.start+j) ∧ x.hb w v ∧ x.hb v e := by
  obtain ⟨length,other,src⟩ := wit.valid.sourcesOk e r read.reads read.region
  have hit := List.getElem?_eq_getElem (l := x.sources e) (i := j) (by omega)
  obtain ⟨writes,s,region,inside⟩ := src _ _ hit
  obtain ⟨run,writer,live,entry,same⟩ := operational joint (e := (x.sources e)[j]'(by omega))
    (by intro bad; rw [bad] at writes; contradiction)
  have member := List.mem_of_getElem? hit
  refine ⟨_,s,_,_,hit,fun eq => other ((congrArg (fun w => w ∈ x.sources e) eq).mp member),
    ⟨read.reads,member,by simp [Execution.shared,region]⟩,live,entry,same,
    same.1 ▸ writes,same.1 ▸ region,inside,?_,wit.valid.coherence e r j _ read.reads read.region hit⟩
  rw [← read.chosen,Execution.chosen_byte wit.valid.chosenOk read.reads read.region hit,
    Execution.atAddress,region,produced same]

/-- Exclude two distinct, equal-range, non-tearing writers. This does
not impose a fictitious single-writer condition on mixed-width reads. -/
theorem Read.no_tear (read : Read joint a i m e r bs)
    (src : x.readsFrom e w) (same : (x.event w).region = some r) (nt : (x.event w).noTear)
    (other : x.readsFrom e f) (also : (x.event f).region = some r) (whole : (x.event f).noTear) :
    w = f :=
  wit.valid.tear e w f read.noTear src nt ⟨r,read.region,same⟩ ⟨r,also,same⟩ whole other

theorem Read.sc_source (read : Read joint a i m e r bs)
    (src : x.readsFrom e w) (same : (x.event w).region = some r) (sc : (x.event w).sc) :
    x.synchronizes w e ∧ x.hb w e ∧ ∀ mo, x.memoryOrder mo → mo w e ∧
      ∀ v, (x.event v).writes → (x.event v).sc → (x.event v).region = some r →
        ¬ (mo w v ∧ mo v e) := by
  have sw : x.synchronizes w e := .inl ⟨src,read.sc,sc,r,read.region,same⟩
  have hb : x.hb w e := .edge (.inr (.inl sw))
  exact ⟨sw,hb,fun mo valid => ⟨valid.2.1 _ _ hb,fun v write atomic range =>
    x.sc_no_intervening mo valid e w v src sw write atomic ⟨r,range,read.region⟩⟩⟩

/-- A load, wait comparison, or failed compare-exchange is strictly a
reader. No byte of another operation can be sourced from it. -/
def Only (joint : CompletedRuns wit platform runs) (a i : Nat) (r : Region) (bs : Bytes) :=
  ∃ e, Read joint a i ⟨.read r true true,bs⟩ e r bs ∧
    ¬(x.event e).writes ∧ ∀ f, ¬x.readsFrom f e

theorem Cut.only (cut : Cut runs δ final) (joint : CompletedRuns wit platform runs)
    (log : final.memoryEvents = h.memoryEvents ++ [⟨.read r true true,bs⟩]) :
    Only joint δ.host.agentSignifier h.memoryEvents.length r bs := by
  obtain ⟨e,point⟩ := cut.last joint log
  have no : ¬(x.event e).writes := by rw [point.entry.1]; exact id
  refine ⟨e,point.read trivial trivial trivial rfl,no,?_⟩
  rintro f ⟨rd,mem,_⟩
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_,s,here,_⟩ := wit.valid.chosenOk f rd
  exact no ((wit.valid.sourcesOk f s rd here).2.2 j e hit).1

/-- The old bytes used for the modifier are exactly those chosen by
the read at the same position. There is no intermediate write event. -/
def Updated (joint : CompletedRuns wit platform runs) (a i : Nat) (r : Region) (bs payload : Bytes)
    (op : ModifyBytes) :=
  ∃ e, Read joint a i ⟨.rmw r payload op,bs⟩ e r bs ∧
    AtomicModification.Update x e r bs payload op ∧ x.produced e = op bs payload

theorem Cut.updated (cut : Cut runs δ final) (joint : CompletedRuns wit platform runs)
    (log : final.memoryEvents = h.memoryEvents ++ [⟨.rmw r payload op,bs⟩]) :
    Updated joint δ.host.agentSignifier h.memoryEvents.length r bs payload op := by
  obtain ⟨e,point⟩ := cut.last joint log
  have read := point.read (r := r) trivial trivial trivial rfl
  have update : AtomicModification.Update x e r bs payload op := ⟨read.toRead,point.entry.1⟩
  exact ⟨e,read,update,update.result⟩

end Ecma262.Runtime.AtomicsValidity
