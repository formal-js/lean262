module

public import Ecma262.Runtime.Binary

@[expose] public section

namespace Ecma262.Runtime
open Memory

/-- Read choices are associated with event occurrences, even when two
occurrences have identical fields. -/
def MemoryEntry.matchesEvent {E : Type} (entry : MemoryEntry) (x : Execution E) (e : E) : Prop :=
  x.event e = entry.event ∧ (entry.event.reads → x.chosen e = entry.chosen)

/-- For finite agent runs, neither an extra source write nor an omitted read
is permitted when passing from the operational trace to the memory model. -/
structure Generated {E : Type} (x : Execution E) (logs : Nat → List MemoryEntry) : Prop where
  emitted : ∀ a i m, (logs a)[i]? = some m →
    ∃ e, x.agent e = a ∧ x.index e = i ∧ m.matchesEvent x e
  covered : ∀ e, ∃ m, (logs (x.agent e))[x.index e]? = some m ∧ m.matchesEvent x e

structure AgentRun where
  resultType : Type
  dispatch : Dispatch
  start : Heap
  finish : Heap
  program : Program resultType
  result : Outcome resultType
  empty : start.memoryEvents = []
  initialCalls : start.growthCalls = []
  evaluates : Runs dispatch start program finish result

def logsOf (runs : Nat → Option AgentRun) (agent : Nat) : List MemoryEntry :=
  match runs agent with | none => [] | some run => run.finish.memoryEvents

def AgentRun.created (run : AgentRun) (block : Nat) :=
  run.start.sharedBlocks block = none ∧ (run.finish.sharedBlocks block).isSome = true

namespace Growth

variable {E : Type} (x : Execution E)

/-- Count the preceding runtime events, ignoring host-only occurrences
inserted by an embedding in the full agent event list. -/
def position (logs : Nat → List MemoryEntry) (e : E) : Nat :=
  (((logs (x.agent e)).take (x.index e)).filter
    (fun m => match m.event with | .host => false | _ => true)).length

def written (block : Nat) (little : Bool) (e : E) : Option Nat :=
  match x.event e with
  | .write r .sc _ bs =>
    if r.block = block ∧ r.start = 0 ∧ r.size = 8 then
      some (Buffer.unpack (Buffer.endian little bs)) else none
  | .rmw r bs op =>
    if r.block = block ∧ r.start = 0 ∧ r.size = 8 then
      some (Buffer.unpack (Buffer.endian little (op (x.chosen e) bs))) else none
  | _ => none

/-- HostGrowSharedArrayBuffer does not prescribe a read event or its
timing. A possible observation is a cut in memory order inside the call.
For a normal handled result the update itself is the linearization point.
All writes to its length block (including the fallback algorithm) must
respect nondecreasing lengths in that same order. -/
structure Observed (logs : Nat → List MemoryEntry) (mo : Rel E) (a : Nat)
    (little : Bool) (call : GrowthCall) : Prop where
  increasing : ∀ e f n k, written x call.block little e = some n →
    written x call.block little f = some k → mo e f → n ≤ k
  inBounds : ∃ before : E → Prop,
    (∀ e f, before f → mo e f → before e) ∧
    (∀ e, x.agent e = a → x.event e ≠ .host → position x logs e < call.start → before e) ∧
    (∀ e, x.agent e = a → x.event e ≠ .host → call.finish ≤ position x logs e → ¬before e) ∧
    (∀ e n, before e → written x call.block little e = some n → n ≤ call.requested) ∧
    (∀ i, call.update = some i → ∃ e, x.agent e = a ∧ position x logs e = i ∧
      written x call.block little e = some call.requested ∧ ∀ f, before f ↔ mo f e)

def Valid (runs : Nat → Option AgentRun) (logs : Nat → List MemoryEntry) : Prop :=
  ∃ mo, x.memoryOrder mo ∧ ∀ a run, runs a = some run →
    ∀ call ∈ run.finish.growthCalls, Observed x logs mo a run.dispatch.host.agent.littleEndian call

theorem noHooks {runs : Nat → Option AgentRun} {logs}
    (valid : x.Valid) (empty : ∀ a r, runs a = some r → r.finish.growthCalls = []) :
    Valid x runs logs := by
  obtain ⟨mo,order⟩ := valid.sequential
  refine ⟨mo,order,?_⟩
  intro a r ha call mem
  simp [empty a r ha] at mem

end Growth

/-- Joint check on completed agent traces. Agents sharing a block agree on
its capacity, and a fresh allocation has a unique creator. Scheduling, job
queues, and host transfer of shared references are separate obligations. -/
structure ValidRuns {E : Type} (x : Execution E) (runs : Nat → Option AgentRun) : Prop where
  generated : Generated x (logsOf runs)
  valid : x.Valid
  growth : Growth.Valid x runs (logsOf runs)
  uniqueCreator : ∀ a b r s block, runs a = some r → runs b = some s →
    r.created block → s.created block → a = b
  capacities : ∀ a b r s block i j, runs a = some r → runs b = some s →
    r.finish.sharedBlocks block = some i → s.finish.sharedBlocks block = some j → i = j
  bounds : ∀ e region, (x.event e).region = some region →
    ∃ run cap, runs (x.agent e) = some run ∧ run.finish.sharedBlocks region.block = some cap ∧
      region.start + region.size ≤ cap

theorem Generated.event_unique {E} {x : Execution E} {logs} (g : Generated x logs)
    (atIndex : (logs agent)[i]? = some m) :
    ∃ e, x.agent e = agent ∧ x.index e = i ∧ m.matchesEvent x e ∧
      ∀ e', x.agent e' = agent → x.index e' = i → e' = e := by
  obtain ⟨e,ha,hi,hm⟩ := g.emitted _ _ _ atIndex
  exact ⟨e,ha,hi,hm,fun e' ha' hi' => x.unique e' e (ha'.trans ha.symm) (hi'.trans hi.symm)⟩

theorem ValidRuns.read_composed {E} {x : Execution E} {runs} (v : ValidRuns x runs)
    (atIndex : (logsOf runs agent)[i]? = some m) (reads : m.event.reads)
    (region : m.event.region = some r) :
    ∃ e, x.agent e = agent ∧ x.index e = i ∧ x.Compose r.start (x.sources e) m.chosen := by
  obtain ⟨e,ha,hi,he,hc⟩ := v.generated.emitted _ _ _ atIndex
  have hr : (x.event e).reads := he.symm ▸ reads
  obtain ⟨_,r',hs,h⟩ := v.valid.chosenOk e hr
  rw [he, region] at hs
  cases hs
  exact ⟨e,ha,hi,hc reads ▸ h⟩

end Ecma262.Runtime
