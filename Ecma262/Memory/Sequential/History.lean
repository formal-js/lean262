module

public import Ecma262.Memory.Sequential.Decision
public import Ecma262.Memory.Agents

@[expose] public section

namespace Ecma262.Memory.Sequential
open CandidateExecution

variable {n : Nat} {x : Execution (Fin n)} {agent : Nat}

/-- Construct the actual CandidateExecution records as successive
prefixes. The agent is present even when the execution has no events. -/
def choice (x : Execution (Fin n)) (e : Fin n) : Option Bytes :=
  match x.event e with
  | .read .. | .rmw .. => some (x.chosen e)
  | _ => none

def snapshot (x : Execution (Fin n)) (agent : Nat) : Nat → CandidateExecution (Fin n)
  | 0 => .initial [agent]
  | k+1 =>
    let prev := snapshot x agent k
    if lt : k < n then prev.append (x.agent ⟨k,lt⟩) ⟨k,lt⟩ none (choice x ⟨k,lt⟩)
    else prev

theorem record (owner : ∀ e, x.agent e = agent) (k : Nat) :
    ∃ es, (snapshot x agent k).eventsRecords = [⟨agent,es,[]⟩] ∧
      es.length = min k n ∧ ∀ e, e ∈ es ↔ e.val < k := by
  induction k with
  | zero => exact ⟨[],rfl,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨es,recEq,size,present⟩ := ih
    rw [snapshot]
    split
    · rename_i lt
      refine ⟨es ++ [⟨k,lt⟩],by simp [append,recEq,extend,owner],?_,?_⟩
      · simp only [List.length_append,List.length_singleton,size]; omega
      · intro e
        simp only [List.mem_append,List.mem_singleton,present,Fin.ext_iff]
        omega
    · refine ⟨es,recEq,by omega,?_⟩
      intro e
      rw [present]
      omega

theorem no_pairs (owner : ∀ e, x.agent e = agent) (k : Nat) (e f : Fin n) :
    ¬ (snapshot x agent k).agentSync e f := by
  obtain ⟨_,shape,_⟩ := record owner k
  simp [agentSync,shape]

theorem ready (one : Local x) (owner : ∀ e, x.agent e = agent)
    (valid : x.Valid) (e : Fin n) :
    (snapshot x agent e.val).Ready x e none (choice x e) := by
  obtain ⟨es,shape,size,present⟩ := record owner e.val
  refine ⟨?_,?_,?_,by simp,?_,?_⟩
  · exact ⟨_,by rw [shape]; exact .head _,(owner e).symm⟩
  · intro r mem _
    rw [shape] at mem
    cases List.mem_singleton.mp mem
    exact (one.index e).trans ((Nat.min_eq_left (Nat.le_of_lt e.isLt)).symm.trans size.symm)
  · simp [eventSet,shape,present]
  · intro b
    unfold choice
    cases x.event e <;> simp [Event.reads,eq_comm]
  · exact fun r reg reads => x.chosen_size valid e r reads reg

def history (one : Local x) (owner : ∀ e, x.agent e = agent)
    (valid : x.Valid) : History x where
  members := [agent]
  distinct := by simp
  atTime := snapshot x agent
  start := rfl
  step := by
    intro k
    rw [snapshot]
    split
    · rename_i lt
      exact .emit (ready one owner valid ⟨k,lt⟩)
    · exact .idle
  covers := by
    intro e
    obtain ⟨es,shape,_,present⟩ := record owner n
    exact ⟨n,⟨agent,es,[]⟩,by rw [shape];exact .head _,(present e).mpr e.isLt⟩
  pairs := by
    intro e f
    simp [one.agentSync,no_pairs owner]

def idle (canBlock : Bool) : Waiters.Schedule where
  canBlock := fun _ => canBlock
  clock := fun _ _ => ⟨0,by decide⟩
  state := fun _ => {}
  start := rfl
  tick := fun _ => .idle
  fair := by simp

def witness (one : Local x) (owner : ∀ e, x.agent e = agent)
    (valid : x.Valid) (canBlock : Bool) (noSync : ∀ e, x.event e ≠ .synchronize)
    (aligned : ∀ e r, (x.event e).region = some r → (x.event e).reads →
      (x.event e).noTear → r.start % r.size = 0) : ExecutionWitness x where
  history := history one owner valid
  valid := valid
  host := fun _ _ h => False.elim (one.hostSync _ _ h)
  aligned := aligned
  schedule := idle canBlock
  syncs := by simp [idle,noSync]
  edges := by simp [idle,history,no_pairs owner]

end Ecma262.Memory.Sequential
