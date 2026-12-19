import Ecma262.Runtime.MemoryStability
import Ecma262.Runtime.DataBlocks.Shared
import Ecma262.Runtime.Runner.Certified
import Ecma262.Memory.Sequential.Unique

namespace Checks.MemoryStability
open Ecma262 Runtime Memory Runner Runtime.MemoryStability Runtime.DataBlocks
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 4096

namespace Swaps

def fixture : Heap :=
  {empty with sharedBlocks := fun _ => some 2, memoryEvents :=
    [⟨.write ⟨0,0,2⟩ .sc true [0,0],[]⟩,writeEntry 0 0 1,writeEntry 0 1 2,
      readEntry 0 1 2,readEntry 0 0 1,⟨.read ⟨0,0,2⟩ true true,[1,2]⟩]}

def graph : Execution (Fin 6) := Single.execution 0 fixture

theorem original : graph.Valid :=
  ((Single.accepts_iff 0 fixture).mp (by decide +kernel)).valid

theorem none_init (e : Fin 6) : ¬(graph.event e).init := by
  match e with
  | 0 | 1 | 2 | 3 | 4 | 5 => exact id

theorem writes : Adjacent graph 1 2 := by
  refine ⟨rfl,rfl,.inr ⟨⟨trivial,id,id⟩,⟨trivial,id,id⟩,?_⟩,
    fun w init => False.elim (none_init w init)⟩
  intro r s i first second
  change some (Region.mk 0 0 1) = some r at first
  change some (Region.mk 0 1 1) = some s at second
  cases first; cases second
  simp only [Region.contains]
  omega

theorem reads : Adjacent graph 3 4 :=
  ⟨rfl,rfl,.inl ⟨⟨trivial,id⟩,⟨trivial,id⟩⟩,fun w init => False.elim (none_init w init)⟩

theorem reordered :
    writes.result.Valid ∧ writes.result.agentOrder 2 1 ∧
    reads.result.Valid ∧ reads.result.agentOrder 4 3 ∧
    writes.result.valueOfRead 5 [1,2] ∧ reads.result.valueOfRead 5 [1,2] :=
  ⟨writes.valid original,writes.reversed,reads.valid original,reads.reversed,
    (writes.valid original).chosenOk 5 trivial,(reads.valid original).chosenOk 5 trivial⟩

end Swaps

/- Distinct memory blocks at equal integer indices. Pinned lines
52886, 53103 and 53221. This example uses two actual shared allocations,
two SetValueInBuffer calls and one GetRawBytesFromSharedBlock call. -/
namespace Blocks

def dispatch (δ : Dispatch) := {δ with host := {}}
def cell (b : DataBlock) : Cell :=
  {base := Ordinary.create none,buffer := some {data := some b,byteLength := 1}}

def setup : Program (ObjectId × ObjectId × DataBlock) := do
  let left ← createSharedByteDataBlock 1
  let right ← createSharedByteDataBlock 1
  let x ← alloc (cell left)
  let y ← alloc (cell right)
  return (x,y,right)

def first := initialized empty 0 1
def second := initialized first 1 1
def ready := (second.set ⟨0⟩ (cell (.shared 0 1))).set ⟨1⟩ (cell (.shared 1 1))
def put (o : ObjectId) (n : Int) := setValueInBuffer o 0 .u8 (.number (.ofInt n)) true .unordered
def program (reverse : Bool) : Program Bytes := do
  let (x,y,right) ← setup
  if reverse then
    put y 2
    put x 1
  else
    put x 1
    put y 2
  getRawBytesFromSharedBlock right 0 .u8 true .unordered

def left := writeEntry 0 0 1
def right := writeEntry 1 0 2
def finish (reverse : Bool) (b : Fin 256) :=
  emit ready (if reverse then [right,left,readEntry 1 0 b] else [left,right,readEntry 1 0 b])

variable (δ : Dispatch)

theorem allocate : Runs (dispatch δ) empty setup ready (.ok (⟨0⟩,⟨1⟩,.shared 1 1)) := by
  unfold setup
  have one : Runs (dispatch δ) empty (createSharedByteDataBlock 1) first (.ok (.shared 0 1)) :=
    (create_shared 1).mpr ⟨0,rfl,rfl,rfl⟩
  have two : Runs (dispatch δ) first (createSharedByteDataBlock 1) second (.ok (.shared 1 1)) :=
    (create_shared 1).mpr ⟨1,rfl,rfl,rfl⟩
  refine one.bind_normal (two.bind_normal ?_)
  exact .step (.alloc (o := ⟨0⟩) rfl) (.step (.alloc (o := ⟨1⟩) rfl) .done)

theorem store {h : Heap} (id : Nat) (n : Int) (b : Fin 256)
    (live : h.objects ⟨id⟩ = some (cell (.shared id 1)))
    (enc : Buffer.numericToRawBytes canonicalNaN 0 .u8 (.number (.ofInt n)) true rfl = [b]) :
    Runs (dispatch δ) h (put ⟨id⟩ n) (emit h [writeEntry id 0 b]) (.ok ()) := by
  refine .step (.read live) (.step .resolve (.step .resolve (.step .agent ?_)))
  unfold writeEntry
  rw [←enc]
  exact .step (.recordWrite (show
    (Buffer.numericToRawBytes canonicalNaN 0 .u8 (.number (.ofInt n)) true rfl).length = 1
    by rw [enc]; rfl)) .done

theorem execute (rev : Bool) (b : Fin 256) :
    Runs (dispatch δ) empty (program rev) (finish rev b) (.ok [b]) := by
  unfold program
  refine (allocate δ).bind_normal ?_
  have one := store δ 0 1 1 (h := ready) rfl (by decide +kernel)
  have two := store δ 1 2 2 (h := ready) rfl (by decide +kernel)
  cases rev
  · refine one.bind_normal ?_
    refine (store δ 1 2 2 (h := emit ready [left]) rfl (by decide +kernel)).bind_normal ?_
    exact .step (.recordRead (chosen := [b]) rfl) .done
  · refine two.bind_normal ?_
    refine (store δ 0 1 1 (h := emit ready [right]) rfl (by decide +kernel)).bind_normal ?_
    exact .step (.recordRead (chosen := [b]) rfl) .done

def observed (rev : Bool) : Fin 256 := if rev then 1 else 2
def log (rev : Bool) := finish rev (observed rev)

def sources (e : Fin 5) : List (Fin 5) := if e.val = 4 then [3] else []

def graph (rev : Bool) : Execution (Fin 5) :=
  if rev then Single.candidate 0 (log true).memoryEvents sources
  else Single.candidate 0 (log false).memoryEvents sources

theorem localLog (rev : Bool) : Sequential.Local (graph rev) := by
  cases rev <;> exact ⟨fun _ _ => rfl,fun _ => rfl,fun _ _ => id,fun _ _ => id⟩

theorem valid (rev : Bool) : (graph rev).Valid := by
  cases rev <;> exact (Sequential.check_iff (localLog _)).mp (by decide +kernel)

theorem checked (rev : Bool) : Single.Regular (log rev) := by
  cases rev <;> decide +kernel

theorem regular (rev : Bool) (e : Fin 5) : Single.ordinary ((graph rev).event e) = true := by
  cases rev
  · exact (checked false).event 0 e
  · exact (checked true).event 0 e

def witness (rev : Bool) : ExecutionWitness (graph rev) :=
  Sequential.witness (localLog rev) (agent := 0) (by cases rev <;> intro <;> rfl) (valid rev)
    (dispatch δ).host.agentCanSuspend
    (by
      intro e sync
      have eq := regular rev e
      rw [sync] at eq
      contradiction)
    (fun e _ => Single.alignment (regular rev e))

theorem joint (rev : Bool) :
    ValidRuns (graph rev) (Single.runs (Single.pack (execute δ rev (observed rev)))) := by
  cases rev
  · exact Single.validRuns (Single.pack (execute δ false (observed false)))
      (source := sources) (valid false) rfl (show Single.Bounded (log false) by decide +kernel)
  · exact Single.validRuns (Single.pack (execute δ true (observed true)))
      (source := sources) (valid true) rfl (show Single.Bounded (log true) by decide +kernel)

def completed (rev : Bool) :
    CompletedRuns (witness δ rev) (Platform.ofSettings (dispatch δ).host.agent)
      (Single.runs (Single.pack (execute δ rev (observed rev)))) := by
  refine .ofValidRuns _ (joint δ rev) ?_ ?_ ?_
  · intro e eq
    have reg := regular rev e
    rw [eq] at reg
    contradiction
  · intro i
    change i ∈ [0] ↔ _
    simp [Single.runs_iff,Single.pack]
    rfl
  · intro i run hit
    obtain ⟨rfl,rfl⟩ := (Single.runs_iff ..).mp hit
    exact ⟨rfl,rfl,rfl⟩

theorem forced (rev : Bool) {y : Execution (Fin 5)} (loc : Sequential.Local y)
    (ok : y.Valid) (same : y.event = (graph rev).event) :
    y.sources 4 = [3] ∧ y.chosen 4 = [observed rev] := by
  have reads : ((graph rev).event 4).reads := by cases rev <;> trivial
  rw [←Sequential.forced_sources (localLog rev) loc (valid rev) ok same.symm reads,
    ←Sequential.forced_values (localLog rev) loc (valid rev) ok same.symm reads]
  cases rev <;> exact ⟨rfl,rfl⟩

/-- The same read of the second block now necessarily observes a byte
from the *first* block. Both orders have completed runtime witnesses.
The block-sensitive proposal in the runner is not used as an oracle. -/
theorem different_results :
    (∀ rev, Nonempty (CompletedRuns (witness δ rev) (Platform.ofSettings (dispatch δ).host.agent)
      (Single.runs (Single.pack (execute δ rev (observed rev)))))) ∧
    (∀ x y : Execution (Fin 5), Sequential.Local x → Sequential.Local y → x.Valid → y.Valid →
      x.event = (graph false).event → y.event = (graph true).event →
      x.chosen 4 = [2] ∧ y.chosen 4 = [1] ∧ x.chosen 4 ≠ y.chosen 4) := by
  refine ⟨fun rev => ⟨completed δ rev⟩,?_⟩
  intro x y one two ok ok' same same'
  rw [(forced false one ok same).2,(forced true two ok' same').2]
  decide

def transposed := swap (graph false) 2 3 rfl

theorem unchanged_choice_fails :
    ¬(graph false).overlapping 2 3 ∧ ¬(graph false).equalRange 2 3 ∧
    ¬transposed.Valid := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨r,s,rr,ss,eq,_⟩
    change some (Region.mk 0 0 1) = some r at rr
    change some (Region.mk 1 0 1) = some s at ss
    cases rr; cases ss; contradiction
  · rintro ⟨r,rr,ss⟩
    change some (Region.mk 0 0 1) = some r at rr
    change some (Region.mk 1 0 1) = some r at ss
    cases rr; contradiction
  intro ok
  apply (ok.coherence 4 ⟨1,0,1⟩ 0 3 trivial rfl rfl).2
  exact ⟨2,⟨0,0,1⟩,trivial,rfl,⟨by decide,by decide⟩,
    .edge (.inl ⟨rfl,show 2 < 3 by decide⟩),.edge (.inl ⟨rfl,show 3 < 4 by decide⟩)⟩

/-- For either order, one read has a fixed result throughout its
history and the byte can be traced to the last concrete store. -/
theorem traced (rev : Bool) :
    let x := graph rev
    let wit := witness δ rev
    ∃ n, (∀ k, n ≤ k → ∀ bs, (wit.history.atTime k).hasChoice 4 bs ↔ bs = [observed rev]) ∧
      ∃ run m, Single.runs (Single.pack (execute δ rev (observed rev))) (x.agent 3) = some run ∧
        run.finish.memoryEvents[position (completed δ rev) 3]? = some m ∧
        m.event.writes ∧ (payload m)[0]? = some (observed rev) := by
  let wit := witness δ rev
  obtain ⟨n,present⟩ := wit.history.covers 4
  have choice : (wit.history.atTime n).hasChoice 4 [observed rev] :=
    (wit.history.choices n 4 _).mpr ⟨present,by cases rev <;> trivial,by cases rev <;> rfl⟩
  refine ⟨n,fun k later bs => (stable (cs := bs) wit.valid choice later).1,?_⟩
  have range : ((graph rev).event 4).region = some ⟨1,0,1⟩ := by cases rev <;> rfl
  obtain ⟨w,s,run,m,hit,live,entry,write,_,inside,payload⟩ :=
    source (completed δ rev) choice range 0 (by decide)
  have eq : w = 3 := by
    have src : (graph rev).sources 4 = [3] := by cases rev <;> rfl
    rw [src] at hit
    exact (Option.some.inj hit).symm
  subst w
  exact ⟨run,m,live,entry,write,by simpa using payload.symm⟩

end Blocks
end Checks.MemoryStability
