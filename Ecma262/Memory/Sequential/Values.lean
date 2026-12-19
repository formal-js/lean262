module

public import Ecma262.Memory.Sequential.Check

@[expose] public section

namespace Ecma262.Memory.Sequential
open Execution

variable {n : Nat} {x : Execution (Fin n)} {a b w : Fin n} {r : Region}
  {i j : Nat} {ws : List (Fin n)} {bs : Bytes}

theorem read_region {e : Event} (reads : e.reads) : ∃ s, e.region = some s := by
  cases e <;> first | exact ⟨_,rfl⟩ | contradiction

theorem covers_iff {e : Event} : covers e i ↔ ∃ s, e.region = some s ∧ s.contains i := by
  unfold covers
  cases e.region <;> simp

theorem crossing_iff : crossing (x.event a) (x.event b) ↔ x.overlapping a b := by
  unfold crossing overlapping
  cases (x.event a).region <;> cases (x.event b).region <;> simp [Region.overlap,Region.contains]
  rename_i r s
  intro _ _
  constructor
  · intro h
    exact ⟨max r.start s.start,by omega⟩
  · rintro ⟨_,_,_⟩; omega

theorem BytesOk.at_index (ok : BytesOk x a i ws bs) (hit : ws[j]? = some w) :
    ∃ val, Byte x a (i+j) w val := by
  induction ws generalizing i j bs with
  | nil => simp at hit
  | cons v vs ih =>
    cases bs with
    | nil => contradiction
    | cons c cs =>
      rw [BytesOk] at ok
      cases j with
      | zero => cases hit; exact ⟨c,ok.1⟩
      | succ j =>
        rw [←Nat.add_assoc,Nat.add_right_comm]
        exact ih ok.2 hit

theorem Read.regular (ok : Read x a) (reg : (x.event a).region = some r) :
    (x.sources a).length = r.size ∧ BytesOk x a r.start (x.sources a) (x.chosen a) := by
  simpa only [start,reg,Option.getD_some] using And.intro ok.1 ok.2.1

theorem Check.earlier (ok : Check x) (reads : (x.event a).reads)
    (mem : w ∈ x.sources a) : w < a := by
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_,lt,_⟩ := (ok.2 _ reads).2.1.at_index hit
  exact lt

theorem Check.sources (ok : Check x) : x.validSources := by
  intro a r reads reg
  obtain ⟨size,bytes⟩ := (ok.2 a reads).regular reg
  refine ⟨size,fun mem => Nat.lt_irrefl a.val (ok.earlier reads mem),?_⟩
  intro j w hit
  obtain ⟨_,_,write,cov,_⟩ := bytes.at_index hit
  exact ⟨write,covers_iff.mp cov⟩

theorem BytesOk.compose (ok : BytesOk x a i ws bs)
    (prev : ∀ b, b < a → (x.event b).reads → x.valueOfRead b (x.chosen b)) :
    x.Compose i ws bs := by
  induction ws generalizing i bs with
  | nil => cases bs <;> first | exact .nil | contradiction
  | cons v vs ih =>
    cases bs with
    | nil => contradiction
    | cons c cs =>
      rw [BytesOk] at ok
      obtain ⟨⟨lt,write,_,val,_⟩,tail⟩ := ok
      have rest := ih tail
      cases ev : x.event v <;> rw [ev] at write <;> try contradiction
      case write =>
        exact .write ev (by simpa [atAddress,produced,ev,Event.region] using val) rest
      case rmw =>
        obtain ⟨_,_,reg,prior⟩ := prev v lt (by rw [ev]; trivial)
        rw [ev] at reg
        cases reg
        exact .rmw ev prior (by simpa [atAddress,produced,ev,Event.region] using val) rest

theorem Check.values (ok : Check x) : x.validChosen := by
  intro e
  induction e using WellFounded.induction (measure (fun i : Fin n => i.val)).wf with
  | h a ih =>
    intro reads
    obtain ⟨r,reg⟩ := read_region reads
    exact ⟨reads,r,reg,((ok.2 a reads).regular reg).2.compose ih⟩

theorem Check.tear (ok : Check x) : x.tearFree := by
  rintro a w v noTear src wn ⟨r,ar,wr⟩ ⟨s,vs,ws⟩ vn other
  cases Option.some.inj (wr.symm.trans ws)
  exact (ok.2 a src.1).2.2 noTear w src.2.1 ⟨wn,wr.trans ar.symm⟩
    v other.2.1 ⟨vn,vs.trans ar.symm⟩

end Ecma262.Memory.Sequential
