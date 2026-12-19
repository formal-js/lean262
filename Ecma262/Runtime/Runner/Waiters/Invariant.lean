module

public import Ecma262.Runtime.Runner.Waiters.Trace
public import Ecma262.Memory.Waiters.Extension

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Runner.Waiters
open Memory Memory.Waiters

/-- The log includes both ordinary memory events and Synchronize
events. A synchronization reference points into that entire log.
Every acquisition edge has a unique earlier release as its source. -/
structure Invariant (a : Agent) (log : List MemoryEntry) (s : State) : Prop where
  syncs : ∀ ref, ref ∈ s.syncs ↔ ref.agent = a ∧
    (log[ref.index]?).map MemoryEntry.event = some .synchronize
  releases : ∀ k ref, (s.lists k).mostRecentLeaveEvent = some ref → ref ∈ s.syncs
  edges : ∀ p q, (p,q) ∈ s.edges → p ∈ s.syncs ∧ q ∈ s.syncs ∧ p.index < q.index
  unique : ∀ p p' q, (p,q) ∈ s.edges → (p',q) ∈ s.edges → p = p'

variable {a : Agent} {log : List MemoryEntry} {s t : State} {ref : Sync}

theorem Invariant.bound (inv : Invariant a log s) (mem : ref ∈ s.syncs) :
    ref.index < log.length := by
  have eq := ((inv.syncs ref).mp mem).2
  apply Nat.lt_of_not_ge
  intro past
  rw [List.getElem?_eq_none past] at eq
  contradiction

private theorem appended (a : Agent) (log : List MemoryEntry) (m : MemoryEntry) (ref : Sync) :
    (ref.agent = a ∧ ((log ++ [m])[ref.index]?).map MemoryEntry.event = some .synchronize) ↔
      (ref.agent = a ∧ (log[ref.index]?).map MemoryEntry.event = some .synchronize) ∨
      m.event = .synchronize ∧ ref = ⟨a,log.length⟩ := by
  rcases ref with ⟨agent,i⟩
  by_cases earlier : i < log.length
  · simp [List.getElem?_append_left earlier, Nat.ne_of_lt earlier]
  by_cases next : i = log.length
  · subst i
    simp [and_comm]
  have later : (log ++ [m]).length ≤ i := by simp; omega
  simp [List.getElem?_eq_none later,List.getElem?_eq_none (Nat.le_of_not_gt earlier),next]

theorem Invariant.event (inv : Invariant a log s) (m : MemoryEntry)
    (plain : m.event ≠ .synchronize) : Invariant a (log ++ [m]) s := by
  refine ⟨?_,inv.releases,inv.edges,inv.unique⟩
  intro ref
  rw [appended,inv.syncs]
  simp [plain]

/-- The event slot immediately after the old log is fresh. Thus a
new incoming edge cannot share its destination with an existing edge. -/
theorem Invariant.extend (inv : Invariant a log s) (ext : Extension a log.length s t emit) :
    Invariant a (if emit then log ++ [⟨.synchronize,[]⟩] else log) t := by
  have keep {r : Sync} (mem : r ∈ s.syncs) : r ∈ t.syncs := (ext.syncs r).mpr (.inl mem)
  have before {p q p' : Sync} (old : (p,q) ∈ s.edges) (other : (p',q) ∈ t.edges) :
      (p',q) ∈ s.edges := by
    rcases ext.edges p' q other with same|⟨_,rfl,_⟩
    · exact same
    · exact False.elim ((Nat.lt_irrefl log.length) (inv.bound (inv.edges _ _ old).2.1))
  constructor
  · intro r
    rw [ext.syncs,inv.syncs]
    cases emit
    · simp
    · simpa using (appended a log ⟨.synchronize,[]⟩ r).symm
  · intro k r last
    rcases ext.releases k r last with prior|fresh
    · exact keep (inv.releases k r prior)
    · exact (ext.syncs r).mpr (.inr fresh)
  · intro p q edge
    rcases ext.edges p q edge with prior|⟨yes,rfl,k,last⟩
    · obtain ⟨left,right,lt⟩ := inv.edges p q prior
      exact ⟨keep left,keep right,lt⟩
    · have old := inv.releases k p last
      exact ⟨keep old,(ext.syncs _).mpr (.inr ⟨yes,rfl⟩),inv.bound old⟩
  · intro p p' q left right
    by_cases old : (p,q) ∈ s.edges
    · exact inv.unique p p' q old (before old right)
    by_cases prev : (p',q) ∈ s.edges
    · exact inv.unique p p' q (before prev left) prev
    exact ext.unique p p' q left right old prev

theorem Trace.invariant (tr : Trace a block log s) : Invariant a log s := by
  induction tr with
  | start =>
    constructor
    · intro ref; simp
    · intro k ref last; contradiction
    · intro p q edge; cases edge
    · intro p p' q edge; cases edge
  | event _ m plain ih => exact ih.event m plain
  | move _ _ step ih => exact ih.extend step.extension

end Ecma262.Runtime.Runner.Waiters
