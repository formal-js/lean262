module

public import Ecma262.Memory.Sequential.History

@[expose] public section

namespace Ecma262.Memory.Sequential
open CandidateExecution

variable {n : Nat}

/-- Interleave a finite single-agent event log with a complete waiter
schedule. At each clock tick the cluster describes exactly the prefix
of synchronization records emitted so far. The event position need not
advance on every tick. -/
structure Timeline (x : Execution (Fin n)) where
  schedule : Waiters.Schedule
  pos : Nat → Nat
  prev : Fin n → Option (Fin n)
  start : pos 0 = 0
  advances : ∀ k, pos (k+1) = pos k ∨ pos (k+1) = pos k + 1
  limit : ∀ k, pos k ≤ n
  covers : ∃ k, pos k = n
  prior : ∀ e f, prev f = some e →
    e < f ∧ x.event e = .synchronize ∧ x.event f = .synchronize
  syncs : ∀ k ref, ref ∈ (schedule.state k).cluster.syncs ↔
    ∃ e : Fin n, e.val < pos k ∧ x.event e = .synchronize ∧ Waiters.eventRef x e = ref
  edges : ∀ k p, p ∈ (schedule.state k).cluster.edges ↔
    ∃ e f : Fin n, f.val < pos k ∧ prev f = some e ∧ (Waiters.eventRef x e,Waiters.eventRef x f) = p
  pairs : ∀ e f, x.agentSync e f ↔ prev f = some e

namespace Timeline
variable {x : Execution (Fin n)} {agent : Nat} (t : Timeline x)

include t in
theorem forward (e f : Fin n) (sync : x.agentSync e f) : e < f :=
  (t.prior e f ((t.pairs e f).mp sync)).1

/-- Append the optional predecessor at the same instant as its
acquisition. All reads retain the bytes chosen in the supplied execution. -/
def snapshot (agent : Nat) : Nat → CandidateExecution (Fin n)
  | 0 => .initial [agent]
  | i+1 =>
    let before := snapshot agent i
    if lt : i < n then
      let e : Fin n := ⟨i,lt⟩
      before.append (x.agent e) e (t.prev e) (choice x e)
    else before

theorem record (owner : ∀ e, x.agent e = agent) (i : Nat) (bound : i ≤ n) :
    ∃ es ps, (t.snapshot agent i).eventsRecords = [⟨agent,es,ps⟩] ∧
      es.length = i ∧ (∀ e, e ∈ es ↔ e.val < i) ∧
      (∀ e f, (e,f) ∈ ps ↔ f.val < i ∧ t.prev f = some e) := by
  induction i with
  | zero => exact ⟨[],[],rfl,rfl,by simp,by simp⟩
  | succ i ih =>
    have lt : i < n := bound
    obtain ⟨es,ps,shape,size,present,paired⟩ := ih (Nat.le_of_lt lt)
    let next : Fin n := ⟨i,lt⟩
    refine ⟨es ++ [next],ps ++ (t.prev next).toList.map (·,next),?_,by simp [size],?_,?_⟩
    · simp [snapshot,lt,append,shape,extend,owner,next]
    · intro e
      simp only [List.mem_append,List.mem_singleton,present,Fin.ext_iff,next]
      omega
    · intro e f
      rw [List.mem_append,paired]
      have fresh : (e,f) ∈ (t.prev next).toList.map (·,next) ↔
          f = next ∧ t.prev next = some e := by
        cases t.prev next <;> simp [eq_comm,and_comm]
      rw [fresh]
      by_cases eq : f = next
      · subst f
        simp [next]
      · have ne : f.val ≠ i := fun same => eq (Fin.ext same)
        have limit : f.val < i+1 ↔ f.val < i := by omega
        simp [eq,limit]

theorem events (owner : ∀ e, x.agent e = agent) (k : Nat) (e : Fin n) :
    (t.snapshot agent (t.pos k)).eventSet e ↔ e.val < t.pos k := by
  obtain ⟨_,_,shape,_,present,_⟩ := t.record owner _ (t.limit k)
  simp [eventSet,shape,present]

theorem predecessors (owner : ∀ e, x.agent e = agent) (k : Nat) (e f : Fin n) :
    (t.snapshot agent (t.pos k)).agentSync e f ↔ f.val < t.pos k ∧ t.prev f = some e := by
  obtain ⟨_,_,shape,_,_,paired⟩ := t.record owner _ (t.limit k)
  simp [agentSync,shape,paired]

theorem ready (owner : ∀ e, x.agent e = agent) (index : ∀ e, x.index e = e.val)
    (valid : x.Valid) (e : Fin n) :
    (t.snapshot agent e.val).Ready x e (t.prev e) (choice x e) := by
  obtain ⟨es,ps,shape,size,present,_⟩ := t.record owner _ (Nat.le_of_lt e.isLt)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact ⟨_,by rw [shape]; exact .head _,(owner e).symm⟩
  · intro recd mem _
    rw [shape] at mem
    cases List.mem_singleton.mp mem
    exact (index e).trans size.symm
  · simp [eventSet,shape,present]
  · intro p paired
    obtain ⟨lt,left,right⟩ := t.prior p e paired
    exact ⟨⟨_,by rw [shape]; exact .head _,(present p).mpr lt⟩,left,right⟩
  · intro bytes
    unfold choice
    cases x.event e <;> simp [Event.reads,eq_comm]
  · exact fun r reg reads => x.chosen_size valid e r reads reg

def history (owner : ∀ e, x.agent e = agent) (index : ∀ e, x.index e = e.val)
    (valid : x.Valid) : History x where
  members := [agent]
  distinct := by simp
  atTime := fun k => t.snapshot agent (t.pos k)
  start := by rw [t.start]; rfl
  step := by
    intro k
    rcases t.advances k with idle|emit
    · rw [idle]
      exact .idle
    · have lt : t.pos k < n := by have := t.limit (k+1); omega
      rw [emit,snapshot,dite_eq_left lt]
      exact .emit (t.ready owner index valid ⟨_,lt⟩)
  covers := by
    intro e
    obtain ⟨k,done⟩ := t.covers
    exact ⟨k,(t.events owner k e).mpr (by rw [done]; exact e.isLt)⟩
  pairs := by
    intro e f
    rw [t.pairs]
    constructor
    · intro pair
      obtain ⟨k,done⟩ := t.covers
      exact ⟨k,(t.predecessors owner k e f).mpr ⟨by rw [done]; exact f.isLt,pair⟩⟩
    · rintro ⟨k,pair⟩
      exact ((t.predecessors owner k e f).mp pair).2

def witness (owner : ∀ e, x.agent e = agent) (index : ∀ e, x.index e = e.val)
    (valid : x.Valid)
    (aligned : ∀ e r, (x.event e).region = some r → (x.event e).reads →
      (x.event e).noTear → r.start % r.size = 0)
    (host : x.hostSpecific) : ExecutionWitness x where
  history := t.history owner index valid
  valid := valid
  host := host
  aligned := aligned
  schedule := t.schedule
  syncs := by
    intro k ref
    simp only [history,t.syncs,t.events owner]
  edges := by
    intro k p
    simp only [history,t.edges,t.predecessors owner,and_assoc]

end Timeline
end Ecma262.Memory.Sequential
