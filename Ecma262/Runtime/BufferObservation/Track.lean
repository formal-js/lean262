module

public import Ecma262.Runtime.BufferObservation.Order
public import Ecma262.Runtime.History

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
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

variable {wit : ExecutionWitness x} {platform : Platform} {runs : Nat → Option AgentRun}

theorem consistent_programs (joint : CompletedRuns wit platform runs) :
    Consistent x (programs runs joint.logs) := by
  obtain ⟨mo,order,seen⟩ := joint.growth
  refine ⟨wit.valid,?_,mo,order,?_⟩
  · intro a j m hit
    obtain ⟨e,agent,pos,eq,_⟩ := MemoryStability.occurrence joint (a := a) (n := j) hit
    exact ⟨e,agent,pos,eq⟩
  · rintro a l call ⟨p,ha,mem,rfl⟩
    exact seen _ _ ha _ mem

/-- Host sends and receipts can appear anywhere in a session. Split
the trace at the actual local occurrence, not the first matching entry. -/
private theorem split_session {ms : List MemoryEntry} {entry : MemoryEntry}
    (hit : (ms.filter Sharing.operational)[n]? = some entry) :
    ∃ j, ms[j]? = some entry ∧ ((ms.take j).filter Sharing.operational).length = n := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hit
  let ys := ms.filter Sharing.operational
  have split := (List.take_append_drop n ys).symm
  rw [List.drop_eq_getElem_cons lt] at split
  obtain ⟨p,q,all,left,right⟩ := List.filter_eq_append_iff.mp split
  obtain ⟨s,t,mid,skip,_,_⟩ := List.filter_eq_cons_iff.mp right
  rw [mid,←List.append_assoc] at all
  refine ⟨(p++s).length,?_,?_⟩
  · conv => lhs; arg 1; rw [all]
    rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  · conv => lhs; arg 1; arg 2; rw [all]
    rw [List.take_left,List.filter_append,List.filter_eq_nil_iff.mpr skip,List.append_nil,
      left,List.length_take,Nat.min_eq_left (Nat.le_of_lt lt)]

theorem consistent_sessions {participants : Participants} (ok : Sharing.Valid x participants) :
    Consistent x (sessions participants) := by
  obtain ⟨mo,order,seen⟩ := ok.growth
  refine ⟨ok.memory,?_,mo,order,?_⟩
  · intro a j m hit
    change (Sharing.localLog participants a)[j]? = some m at hit
    rw [← Sharing.project] at hit
    obtain ⟨t,atIndex,pos⟩ := split_session hit
    obtain ⟨e,agent,idx,ev⟩ := ok.emitted.emitted _ _ _ atIndex
    refine ⟨e,agent,?_,ev⟩
    unfold Growth.position
    rw [agent,idx]
    exact pos
  · rintro a l call ⟨p,ha,mem,rfl⟩
    exact seen _ _ ha _ mem

theorem ordered (same : x.agent a = x.agent v)
    (lt : Growth.position x ps.log a < Growth.position x ps.log v) :
    x.agentOrder a v := by
  refine ⟨same,Nat.lt_of_not_ge ?_⟩
  intro bad
  unfold Growth.position at lt
  rw [same,show x.index a = x.index v + (x.index a - x.index v) by omega,
    List.take_add,List.filter_append,List.length_append] at lt
  omega

theorem occurrence (ok : Consistent x ps) {h : Heap} {agent : Nat} {entry : MemoryEntry}
    (cut : h.memoryEvents <+: ps.localLog agent) (hit : h.memoryEvents[n]? = some entry) :
    ∃ a, x.agent a = agent ∧ Growth.position x ps.log a = n ∧ entry.matchesEvent x a := by
  obtain ⟨suffix,eq⟩ := cut
  apply ok.occurrence
  rw [←eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose]
  exact hit
end Ecma262.Runtime.BufferObservation
