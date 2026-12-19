module

public import Ecma262.Runtime.Sharing.Length
public import Ecma262.Memory.Composition

@[expose] public section

namespace Ecma262.Runtime.Sharing
open Memory Buffer

variable {E : Type} {x : Execution E} {ps : Participants} {i : Nat}
  {a w : E} {bs : Bytes}

/-- A full length update, which may be an atomic compare-exchange. -/
def Update (x : Execution E) (i : Nat) (w : E) : Prop :=
  (x.event w).region = some ⟨i,0,8⟩ ∧ (x.event w).noTear ∧
    (x.event w).sc ∧ (x.produced w).length = 8

theorem write_value (upd : Update x i w) (little : Bool) :
    Growth.written x i little w = some (unpack (endian little (x.produced w))) := by
  obtain ⟨region,_,sc,len⟩ := upd
  unfold Growth.written Execution.produced
  unfold Execution.produced at len
  cases hw : x.event w <;> rw [hw] at region sc len <;> try contradiction
  case write r order tear payload =>
    cases order <;> try contradiction
    cases region
    simp
  case rmw =>
    cases region
    simp

/-- The first full-width length store precedes all reads under
consideration. Single-byte initialization events can appear in
the log, but coherence rules them out as sources. We require the
range assumption explicitly because byte locations in the pinned
reads-bytes-from test are integer indices. -/
structure LengthSources (x : Execution E) (a : E) (i : Nat) : Prop where
  installed : ∃ w, (x.event w).writes ∧ (x.event w).region = some ⟨i,0,8⟩ ∧ x.hb w a
  candidates : ∀ w ∈ x.sources a, Update x i w ∨
    ((x.event w).init ∧ ∃ j, (x.event w).region = some ⟨i,j,1⟩)

theorem full_updates (valid : x.Valid) (event : x.event a = .read ⟨i,0,8⟩ true true)
    (src : LengthSources x a i) (mem : w ∈ x.sources a) : Update x i w := by
  rcases src.candidates w mem with full|⟨init,j,reg⟩
  · exact full
  obtain ⟨first,writes,installed,hb⟩ := src.installed
  obtain ⟨k,hit⟩ := List.mem_iff_getElem?.mp mem
  have reads : (x.event a).reads := by rw [event]; trivial
  have range : (x.event a).region = some ⟨i,0,8⟩ := by rw [event]; rfl
  obtain ⟨len,_,found⟩ := valid.sourcesOk _ _ reads range
  obtain ⟨_,r,rng,cov⟩ := found _ _ hit
  rw [reg] at rng
  cases rng
  have limit : k < (x.sources a).length := List.getElem?_eq_some_iff.mp hit |>.choose
  rw [len] at limit
  have inRange : (Region.mk i 0 8).contains (0+k) := ⟨Nat.zero_le _,by simpa using limit⟩
  have before : x.hb w first := .edge (.inr (.inr ⟨init,_,_,reg,installed,rfl,
     (by intro eq; cases eq),_,cov,inRange⟩))
  exact False.elim ((valid.coherence _ _ _ _ reads range hit).2
    ⟨first,_,writes,installed,inRange,before,hb⟩)

theorem length_latest (v : Valid x ps) (got : At x ps a (.operation (lengthRead i .sc bs)))
    (src : LengthSources x a i) (little : Bool) :
    ∃ w, w ∈ x.sources a ∧ Growth.written x i little w = some (unpack (endian little bs)) ∧
      x.hb w a ∧ ∀ mo, x.memoryOrder mo → mo w a ∧ ∀ b, (x.event b).writes →
        (x.event b).sc → (x.event b).region = some ⟨i,0,8⟩ → mo b a → b = w ∨ mo b w := by
  obtain ⟨ev,matchBytes⟩ := at_event v got
  change x.event a = .read ⟨i,0,8⟩ true true at ev
  have full := fun w h => full_updates (w := w) v.memory ev src h
  obtain ⟨w,mem,chosen,hb,last⟩ := Execution.latest (a := a) (r := ⟨i,0,8⟩) v.memory
    (by rw [ev]; trivial) (by rw [ev]; rfl) (Nat.succ_pos 7) (by rw [ev]; trivial)
    (by rw [ev]; trivial) full
  have eq : x.chosen a = bs := matchBytes trivial
  exact ⟨w,mem,by rw [write_value (full w mem),←chosen,eq],hb,last⟩

end Ecma262.Runtime.Sharing
