import Ecma262.Runtime.BufferObservation

namespace Checks.BufferObservation
open Ecma262 Runtime Memory Runtime.BufferObservation Sharing Runner
open BufferConstructors (Record)
open BufferAudit (Field)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {E : Type} {x : Execution E} {ps : Ledger} {i : Nat}
  {r initial : Realm} {h z : Heap} {o : ObjectId} {opts : ScriptSyntax.Options}
  {host : Host} {policy : Option Sort.Policy} {access : SharedAccess} {msg : Payload}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- Two independent local choices can decrease before checking the
agent logs. The obstruction to embedding them is a global one. -/
theorem local_drop (ins : Record r h true access) (avail : msg.Available h o)
    (block : msg.lengthBlock = some i) :
    ∃ z, Runs dispatch h (pair r o) z
      (.ok (.number (.ofInt 3),.number (.ofInt 1))) := by
  let a := encodeLength 3 host.agent.littleEndian
  let b := encodeLength 1 host.agent.littleEndian
  let mid := DataBlocks.emit h [lengthRead i .sc a]
  let stop := DataBlocks.emit mid [lengthRead i .sc b]
  have first : Runs dispatch h (Field.fetch r (.object o) (.bytes true)) mid
      (.ok (.number (.ofInt 3))) := by
    refine (Field.public_sample ins avail block).mpr ⟨a,size ..,rfl,?_⟩
    dsimp only [a]
    rw [encoded (by decide : 3 < 2^53)]
    rfl
  have second : Runs dispatch mid (Field.fetch r (.object o) (.bytes true)) stop
      (.ok (.number (.ofInt 1))) := by
    have live : msg.Available mid o := avail
    refine (Field.public_sample (emitted ins _) live block).mpr ⟨b,size ..,rfl,?_⟩
    dsimp only [b]
    rw [encoded (by decide : 1 < 2^53)]
    rfl
  refine ⟨stop,Conventions.question_iff.mpr (.inl ⟨_,_,first,?_⟩)⟩
  exact Conventions.question_iff.mpr (.inl ⟨_,_,second,.done⟩)

theorem global_no_drop (ok : Consistent x ps)
    (B : Block x ps i msg.capacity host.agent.littleEndian)
    (ins : Record r h true access) (avail : msg.Available h o)
    (block : msg.lengthBlock = some i)
    (localCall : Runs dispatch h (pair r o) z
      (.ok (.number (.ofInt 3),.number (.ofInt 1)))) :
    ¬z.memoryEvents <+: ps.localLog host.agentSignifier := by
  intro cut
  obtain ⟨n,m,eq,_,_,_,_,_,cmp⟩ := pair_results ok B block ins avail localCall cut
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  rw [← Value.number.inj a,← Value.number.inj b] at cmp
  exact (by decide +kernel : Number.lessThan (.ofInt 1) (.ofInt 3) ≠ some false) cmp

/- This is a memory relation counterexample, not an assertion that
any particular JavaScript program generates the four-entry trace.
Even two eight-byte SC NoTear reads of the same range, both after a
dedicated full-width initial store, can decrease under the draft's
integer membership test. The intervening write is on another block. -/
namespace OtherBlock

def entries : List MemoryEntry := [
  ⟨.write ⟨0,0,8⟩ .sc true [3,0,0,0,0,0,0,0],[]⟩,
  lengthRead 0 .sc [3,0,0,0,0,0,0,0],
  ⟨.write ⟨1,0,8⟩ .sc true [1,0,0,0,0,0,0,0],[]⟩,
  lengthRead 0 .sc [1,0,0,0,0,0,0,0]]

def graph : Execution (Fin 4) :=
  Single.candidate 0 entries (fun e =>
    if e.val = 1 then List.replicate 8 (0 : Fin 4) else
    if e.val = 3 then List.replicate 8 (2 : Fin 4) else [])

theorem foreign_drop : graph.Valid ∧ Read graph 0 1 ∧ Read graph 0 3 ∧
    graph.agentOrder 1 3 ∧ observed graph true 1 = 3 ∧ observed graph true 3 = 1 ∧
    ¬SameBlock graph 0 := by
  have one : Sequential.Local graph :=
    ⟨fun _ _ => rfl,fun _ => rfl,fun _ _ => id,fun _ _ => id⟩
  have last : Read graph 0 3 := ⟨trivial,trivial,rfl⟩
  refine ⟨(Sequential.check_iff one).mp (by decide +kernel),
    ⟨trivial,trivial,rfl⟩,last,⟨rfl,by decide⟩,by decide +kernel,by decide +kernel,?_⟩
  intro force
  exact Nat.noConfusion (force 3 last 2 (.head _) ⟨1,0,8⟩ rfl)
end OtherBlock

namespace Exchange
def entries : List MemoryEntry := [
  ⟨.write ⟨0,0,8⟩ .sc true [1,0,0,0,0,0,0,0],[]⟩,
  lengthRead 0 .sc [1,0,0,0,0,0,0,0],
  ⟨.rmw ⟨0,0,8⟩ [3,0,0,0,0,0,0,0] (fun _ bs => bs),[1,0,0,0,0,0,0,0]⟩,
  lengthRead 0 .sc [3,0,0,0,0,0,0,0],
  lengthRead 0 .sc [3,0,0,0,0,0,0,0]]

def heap : Heap :=
  {empty with memoryEvents := entries, sharedBlocks := fun i => if i = 0 then some 8 else none}

def graph : Execution (Fin 5) := Single.execution 0 heap

theorem verified : Single.Verified 0 heap :=
  (Single.accepts_iff ..).mp (by decide +kernel)

private theorem cases5 (e : Fin 5) : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 := by omega

def log (id : Nat) := if id = 0 then entries else []
def book : Ledger := ⟨log,log,fun _ _ _ => False⟩

theorem consistent : Consistent graph book := by
  obtain ⟨mo,order⟩ := verified.valid.sequential
  refine ⟨verified.valid,?_,mo,order,by intros; contradiction⟩
  intro id j m hit
  change (log id)[j]? = _ at hit
  unfold log at hit
  split at hit
  · rename_i eq
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hit
    let e : Fin 5 := ⟨j,lt⟩
    refine ⟨e,eq.symm,?_,rfl,fun _ => rfl⟩
    change Growth.position graph book.log e = e.val
    rcases cases5 e with h|h|h|h|h <;> rw [h] <;> rfl
  · simp at hit

/-- A store, a read, a successful exchange and two identical reads.
The source of both later reads is the RMW, not the preceding read. -/
def layout : Block graph book 0 4 true where
  first := 0
  initial := 1
  fits := by decide
  bounded := by decide
  installed := rfl
  same := same_runner 0 0 heap
  published := by
    intro a rd
    rcases cases5 a with rfl|rfl|rfl|rfl|rfl
    · exact False.elim rd.1
    all_goals exact .edge (.inl ⟨rfl,by decide⟩)
  dedicated := by
    intro w r writes _ _
    rcases cases5 w with rfl|rfl|rfl|rfl|rfl
    · exact .inr (.inl rfl)
    · contradiction
    · exact .inr (.inr (.inl ⟨1,3,by decide,by decide,rfl,rfl⟩))
    · contradiction
    · contradiction

theorem latest : observed graph true 1 = 1 ∧ observed graph true 4 = 3 ∧
    observed graph true 1 ≤ observed graph true 4 ∧ ∀ w ∈ graph.sources 4, w = 2 := by
  have earlier : Read graph 0 1 := ⟨trivial,trivial,rfl⟩
  have last : Read graph 0 4 := ⟨trivial,trivial,rfl⟩
  refine ⟨by decide +kernel,by decide +kernel,
    layout.monotone consistent earlier last (.edge (.inl ⟨rfl,by decide⟩)),?_⟩
  exact fun w mem => layout.unique consistent.memory last (by decide +kernel) mem

end Exchange
end Checks.BufferObservation
