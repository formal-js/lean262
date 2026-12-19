module

public import Ecma262.Runtime.MemoryTrace

@[expose] public section

namespace Ecma262.Runtime.Runner.Single

/-- Each position is a distinct occurrence, even for repeated identical
entries. This candidate supplies no extra synchronization edges. -/
def candidate (agent : Nat) (log : List MemoryEntry)
    (source : Fin log.length → List (Fin log.length)) : Memory.Execution (Fin log.length) where
  event e := (log.get e).event
  agent _ := agent
  index := Fin.val
  unique _ _ _ eq := Fin.ext eq
  initial e i lt := ⟨⟨i,Nat.lt_trans lt e.isLt⟩,rfl,rfl⟩
  agentSync _ _ := False
  syncTypes _ _ impossible := impossible.elim
  hostSync _ _ := False
  sources := source
  chosen e := (log.get e).chosen

def runs (r : AgentRun) : Nat → Option AgentRun :=
  fun a => if a = r.dispatch.host.agentSignifier then some r else none

theorem runs_iff (r : AgentRun) (a : Nat) (s : AgentRun) :
    runs r a = some s ↔ a = r.dispatch.host.agentSignifier ∧ r = s := by
  simp [runs]

theorem own (r : AgentRun) : runs r r.dispatch.host.agentSignifier = some r :=
  (runs_iff ..).mpr ⟨rfl,rfl⟩

theorem logs (r : AgentRun) (a : Nat) :
    logsOf (runs r) a = if a = r.dispatch.host.agentSignifier then r.finish.memoryEvents else [] := by
  by_cases same : a = r.dispatch.host.agentSignifier <;> simp [logsOf,runs,same]

theorem generated (r : AgentRun)
    (source : Fin r.finish.memoryEvents.length → List (Fin r.finish.memoryEvents.length)) :
    Generated (candidate r.dispatch.host.agentSignifier r.finish.memoryEvents source) (logsOf (runs r)) := by
  constructor
  · intro a i m found
    rw [logs] at found
    split at found
    next eq =>
      obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp found
      exact ⟨⟨i,lt⟩,eq.symm,rfl,rfl,fun _ => rfl⟩
    simp at found
  intro e
  refine ⟨r.finish.memoryEvents.get e,?_,rfl,fun _ => rfl⟩
  rw [logs,ite_eq_left (by rfl)]
  exact List.getElem?_eq_getElem e.isLt

/-- Events with no memory region impose no block requirement. Every other
event requires a known capacity, including a zero-length region. -/
def fits (h : Heap) (m : MemoryEntry) : Bool :=
  match m.event.region with
  | none => true
  | some b => (h.sharedBlocks b.block).any fun cap => decide (b.start + b.size ≤ cap)

def Bounded (h : Heap) : Prop := h.memoryEvents.all (fits h) = true

instance (h : Heap) : Decidable (Bounded h) := by
  unfold Bounded
  infer_instance

theorem fits_iff (h : Heap) (m : MemoryEntry) :
    fits h m = true ↔ ∀ b, m.event.region = some b →
      ∃ cap, h.sharedBlocks b.block = some cap ∧ b.start + b.size ≤ cap := by
  cases e : m.event.region with
  | none => simp [fits,e]
  | some b => cases c : h.sharedBlocks b.block <;> simp [fits,e,c]

theorem bounded_iff (h : Heap) : Bounded h ↔
    ∀ e : Fin h.memoryEvents.length, ∀ b, (h.memoryEvents.get e).event.region = some b →
      ∃ cap, h.sharedBlocks b.block = some cap ∧ b.start + b.size ≤ cap := by
  simp only [Bounded,List.all_eq_true,fits_iff]
  constructor
  · exact fun ok e => ok _ (List.get_mem _ e)
  intro ok m mem
  obtain ⟨e,rfl⟩ := List.mem_iff_get.mp mem
  exact ok e

theorem validRuns (r : AgentRun)
    {source : Fin r.finish.memoryEvents.length → List (Fin r.finish.memoryEvents.length)}
    (valid : (candidate r.dispatch.host.agentSignifier r.finish.memoryEvents source).Valid)
    (noGrowth : r.finish.growthCalls = []) (bounds : Bounded r.finish) :
    ValidRuns (candidate r.dispatch.host.agentSignifier r.finish.memoryEvents source) (runs r) := by
  refine ⟨generated r source,valid,Growth.noHooks _ valid ?_,?_,?_,?_⟩
  · intro a s present
    cases ((runs_iff ..).mp present).2
    exact noGrowth
  · intro a b s t _ sa tb _ _
    exact ((runs_iff ..).mp sa).1.trans ((runs_iff ..).mp tb).1.symm
  · intro a b s t _ _ _ sa tb hi hj
    cases ((runs_iff ..).mp sa).2
    cases ((runs_iff ..).mp tb).2
    exact Option.some.inj (hi.symm.trans hj)
  intro e b found
  obtain ⟨cap,known,size⟩ := (bounded_iff _).mp bounds e b found
  exact ⟨r,cap,own r,known,size⟩


/-- The finite bounds check is exact. Under the no-growth hypothesis
there is no additional obligation hidden by the one-agent packaging. -/
theorem validRuns_iff (r : AgentRun)
    (source : Fin r.finish.memoryEvents.length → List (Fin r.finish.memoryEvents.length))
    (noGrowth : r.finish.growthCalls = []) :
    ValidRuns (candidate r.dispatch.host.agentSignifier r.finish.memoryEvents source) (runs r) ↔
      (candidate r.dispatch.host.agentSignifier r.finish.memoryEvents source).Valid ∧ Bounded r.finish := by
  constructor
  · intro v
    refine ⟨v.valid,(bounded_iff _).mpr ?_⟩
    intro e b found
    obtain ⟨s,cap,which,known,size⟩ := v.bounds e b found
    cases ((runs_iff ..).mp which).2
    exact ⟨cap,known,size⟩
  exact fun ⟨ok,limits⟩ => validRuns r ok noGrowth limits

end Ecma262.Runtime.Runner.Single
