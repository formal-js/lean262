import Ecma262.Memory.Sequential.Sources
import Ecma262.Memory.Sequential.Unique
import Ecma262.Runtime.Runner.History
import Ecma262.Runtime.Runner.Certified
import Ecma262.Runtime.Sharing

namespace Checks.SharedExecution
open Ecma262 Ecma262.Runtime Ecma262.Memory Ecma262.Runtime.Runner
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def logHeap (log : List MemoryEntry) : Heap :=
  {empty with memoryEvents := log,sharedBlocks := fun i => if i < 2 then some 2 else none}

def first : MemoryEntry := ⟨.write ⟨0,0,1⟩ .init true [0],[]⟩
def second : MemoryEntry := ⟨.write ⟨0,1,1⟩ .init true [0],[]⟩
def store : MemoryEntry := ⟨.write ⟨0,0,2⟩ .sc true [7,8],[]⟩
def modify : MemoryEntry := ⟨.rmw ⟨0,0,2⟩ [9,10] (fun _ bs => bs),[7,8]⟩
def read (bs : Bytes) : MemoryEntry := ⟨.read ⟨0,0,2⟩ true true,bs⟩

def good := logHeap [first,second,store,modify,read [9,10]]
def stale := logHeap [first,second,store,modify,read [7,8]]
def missing := logHeap [first,read [0,0]]
def outOfBounds := logHeap [⟨.write ⟨1,2,1⟩ .init true [0],[]⟩]
def reordered := logHeap [store,first,second]

theorem accepted : Single.Verified 0 good :=
  (Single.accepts_iff ..).mp (by decide +kernel)

theorem stale_rejected : ¬(Single.execution 0 stale).Valid :=
  mt (Sequential.check_iff (Single.one ..)).mpr (by decide +kernel)

theorem missing_rejected : ¬(Single.execution 0 missing).Valid :=
  mt (Sequential.check_iff (Single.one ..)).mpr (by decide +kernel)

theorem early_overlap : ¬(Single.execution 0 reordered).Valid :=
  mt (Sequential.check_iff (Single.one ..)).mpr (by decide +kernel)

theorem exceeds : ¬Single.Verified 0 outOfBounds :=
  mt (Single.accepts_iff ..).mpr (by decide +kernel)

def other : MemoryEntry := ⟨.write ⟨1,0,1⟩ .unordered true [3],[]⟩

/-- The selected writes come from block zero. The second block's store
only interferes under the draft's integer address test. -/
theorem cross_block :
    Propose.read [first,second,other] ⟨0,0,2⟩ = some [0,0] ∧
    ¬(Single.execution 0 (logHeap [first,second,other,read [0,0]])).Valid :=
  ⟨by decide +kernel,mt (Sequential.check_iff (Single.one ..)).mpr (by decide +kernel)⟩

/-- The NoTear alignment assertion is carried by ExecutionWitness,
in addition to the checks on the relations of a valid execution. -/
def unaligned (noTear : Bool) : Heap :=
  {empty with sharedBlocks := fun _ => some 3, memoryEvents :=
    [⟨.write ⟨0,1,2⟩ .unordered false [4,5],[]⟩,
     ⟨.read ⟨0,1,2⟩ false noTear,[4,5]⟩]}

theorem alignment_matters :
    (Single.execution 0 (unaligned true)).Valid ∧
    ¬Single.Verified 0 (unaligned true) ∧ Single.Verified 0 (unaligned false) :=
  ⟨(Sequential.check_iff (Single.one ..)).mp (by decide +kernel),
   mt (Single.accepts_iff ..).mpr (by decide +kernel),
   (Single.accepts_iff ..).mp (by decide +kernel)⟩

def history := (accepted.witness false).history

theorem read_after_five :
    (history.atTime 5).hasChoice ⟨4,by decide⟩ [9,10] ∧
    ¬(history.atTime 4).hasChoice ⟨4,by decide⟩ [9,10] := by
  rw [history.choices,history.choices]
  have eq : history.atTime 5 = Sequential.snapshot (Single.execution 0 good) 0 5 := rfl
  have prior : history.atTime 4 = Sequential.snapshot (Single.execution 0 good) 0 4 := rfl
  rw [eq,prior]
  have own : ∀ e, (Single.execution 0 good).agent e = 0 := fun _ => rfl
  obtain ⟨_,s,_,atFive⟩ := Sequential.record own 5
  obtain ⟨_,t,_,atFour⟩ := Sequential.record own 4
  simp only [CandidateExecution.eventSet,s,t,List.mem_singleton,exists_eq_left,atFive,atFour]
  exact ⟨⟨by decide,trivial,rfl⟩,fun bad => (Nat.lt_irrefl 4) bad.1⟩


/- Pinned lines 52895, 53112 and 53230. Range membership uses an
integer index even though equality and overlap require the same block.
Here both blocks have initialization writes. The most recent write
at byte zero belongs to a different block from the final read. -/
namespace Locations

def third : MemoryEntry := ⟨.write ⟨1,0,1⟩ .init true [0],[]⟩
def entries : List MemoryEntry := [first,second,third,other,read [3,0]]
def graph : Execution (Fin 5) :=
  Single.candidate 0 entries (fun e => if e.val = 4 then ([3,1] : List (Fin 5)) else [])

theorem one : Sequential.Local graph :=
  ⟨fun _ _ => rfl,fun _ => rfl,fun _ _ => id,fun _ _ => id⟩

theorem valid : graph.Valid :=
  (Sequential.check_iff one).mp (by decide +kernel)

theorem forced {y : Execution (Fin 5)} (localLog : Sequential.Local y) (ok : y.Valid)
    (fields : y.event = graph.event) : y.sources 4 = [3,1] ∧ y.chosen 4 = [3,0] := by
  have reads : (graph.event 4).reads := trivial
  exact ⟨(Sequential.forced_sources one localLog valid ok fields.symm reads).symm,
    (Sequential.forced_values one localLog valid ok fields.symm reads).symm⟩

theorem conflict : Propose.read [first,second,third,other] ⟨0,0,2⟩ = some [0,0] ∧
    ¬∃ y : Execution (Fin 5), Sequential.Local y ∧ y.Valid ∧ y.event = graph.event ∧
      y.chosen 4 = [0,0] := by
  refine ⟨by decide +kernel,?_⟩
  rintro ⟨y,loc,ok,ev,chosen⟩
  have ne : ([3,0] : Bytes) ≠ [0,0] := by decide
  exact ne ((forced loc ok ev).2.symm.trans chosen)

theorem decides_without_proposal :
    (Sequential.findSources graph one).isSome = true ∧
    ¬∃ f, (Sequential.assign (Single.execution 0 stale) f).Valid :=
  ⟨by decide +kernel,mt (Sequential.found_iff (Single.one ..)).mpr (by decide +kernel)⟩

end Locations
end Checks.SharedExecution
