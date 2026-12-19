module

public import Ecma262.Runtime.BufferObservation.Block

@[expose] public section

namespace Ecma262.Runtime.BufferObservation
open Memory Sharing
open Sharing.Grow (Request)
open Buffer (endian unpack)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {E : Type} {x : Execution E} {ps : Ledger} {mo : Rel E}
  {a u w v y first : E} {little : Bool} {i n m cap k : Nat}

namespace Block
variable (B : Block x ps i cap little)
include B

/-- Byte initialization may overlap the read, but the intervening
eight-byte store makes every one of those byte sources incoherent. -/
theorem source (valid : x.Valid) (rd : Read x i a) (mem : w ∈ x.sources a) :
    Store x i w ∧ (x.produced w).length = 8 ∧ written x little w ≤ cap := by
  obtain ⟨j,atByte⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨len,_,found⟩ := valid.sourcesOk _ _ rd.1 rd.2.2
  obtain ⟨write,r,reg,cov⟩ := found _ _ atByte
  have same := B.same a rd w mem r reg
  rcases B.dedicated w r write reg same with ⟨init,one⟩|full
  · have limit := (List.getElem?_eq_some_iff.mp atByte).choose
    rw [len] at limit
    have inside : (Region.mk i 0 8).contains (0+j) := ⟨Nat.zero_le _,by simpa using limit⟩
    have ne : r ≠ ⟨i,0,8⟩ := by rintro rfl; cases one
    have before : x.hb w B.first := .edge (.inr (.inr
      ⟨init,r,_,reg,B.first_store.2.2,same,ne,_,cov,inside⟩))
    exact False.elim ((valid.coherence _ _ _ _ rd.1 rd.2.2 atByte).2
      ⟨B.first,_,B.first_store.1,B.first_store.2.2,inside,before,B.published _ rd⟩)
  · exact B.bounds full

theorem synchronized (valid : x.Valid) (rd : Read x i a) (mem : w ∈ x.sources a) :
    x.readsFrom a w ∧ x.synchronizes w a ∧ x.hb w a := by
  have source := (B.source valid rd mem).1
  have fromWrite : x.readsFrom a w := ⟨rd.1,mem,by simp [Execution.shared,source.2.2]⟩
  have sync : x.synchronizes w a :=
    .inl ⟨fromWrite,rd.2.1,source.2.1,_,rd.2.2,source.2.2⟩
  exact ⟨fromWrite,sync,.edge (.inr (.inl sync))⟩

theorem latest (valid : x.Valid) (order : x.memoryOrder mo)
    (rd : Read x i a) (mem : w ∈ x.sources a) (other : Store x i v) (prior : mo v a) :
    v = w ∨ mo v w := by
  by_cases eq : v = w
  · exact .inl eq
  obtain ⟨fromWrite,sync,_⟩ := B.synchronized valid rd mem
  have no := x.sc_no_intervening mo order a w v fromWrite sync other.1 other.2.1
    ⟨_,other.2.2,rd.2.2⟩
  exact .inr ((order.1.2 _ _ eq).resolve_right (fun contrary => no ⟨contrary,prior⟩))

/-- In particular the host's SC write needs no additional NoTear
premise. Two distinct sources would each have to be later than the
other in the very same memory order. -/
theorem unique (valid : x.Valid) (rd : Read x i a)
    (mem : w ∈ x.sources a) (also : v ∈ x.sources a) : v = w := by
  obtain ⟨mo,order⟩ := valid.sequential
  have before := order.2.1 _ _ (B.synchronized valid rd mem).2.2
  have before' := order.2.1 _ _ (B.synchronized valid rd also).2.2
  rcases B.latest valid order rd mem (B.source valid rd also).1 before' with eq|vw
  · exact eq
  rcases B.latest valid order rd also (B.source valid rd mem).1 before with eq|wv
  · exact eq.symm
  exact False.elim (order.1.1.1 _ (order.1.1.2 _ _ _ vw wv))

theorem exact_read (valid : x.Valid) (rd : Read x i a) :
    ∃ w, w ∈ x.sources a ∧ Store x i w ∧ x.chosen a = x.produced w ∧
       x.hb w a ∧ written x little w ≤ cap ∧ (∀ v ∈ x.sources a, v = w) ∧
       ∀ mo, x.memoryOrder mo → ∀ v, Store x i v → mo v a → v = w ∨ mo v w := by
  have len := (valid.sourcesOk _ _ rd.1 rd.2.2).1
  obtain ⟨w,mem⟩ := List.exists_mem_of_length_pos (show 0 < (x.sources a).length by rw [len]; exact Nat.succ_pos 7)
  obtain ⟨store,size,cap⟩ := B.source valid rd mem
  have all := fun v h => B.unique (v := v) valid rd mem h
  exact ⟨w,mem,store,Execution.full_copy valid rd.1 rd.2.2 all store.2.2 size,
    (B.synchronized valid rd mem).2.2,cap,all,fun _ order _ => B.latest valid order rd mem⟩

end Block
end Ecma262.Runtime.BufferObservation
