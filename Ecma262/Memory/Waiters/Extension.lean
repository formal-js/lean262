module

public import Ecma262.Memory.Waiters

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Memory.Waiters

/-- The exact change in Synchronize events and the possible changes
in edges and release records during one waiter transition. The event
index is the position in the agent's full candidate execution. -/
structure Extension (a : Agent) (i : Nat) (s t : State) (emit : Bool) : Prop where
  syncs : ∀ ref, ref ∈ t.syncs ↔ ref ∈ s.syncs ∨ emit = true ∧ ref = ⟨a,i⟩
  keep : ∀ p q, (p,q) ∈ s.edges → (p,q) ∈ t.edges
  edges : ∀ p q, (p,q) ∈ t.edges → (p,q) ∈ s.edges ∨
    emit = true ∧ q = ⟨a,i⟩ ∧ ∃ k, (s.lists k).mostRecentLeaveEvent = some p
  unique : ∀ p p' q, (p,q) ∈ t.edges → (p',q) ∈ t.edges →
    (p,q) ∉ s.edges → (p',q) ∉ s.edges → p = p'
  releases : ∀ k ref, (t.lists k).mostRecentLeaveEvent = some ref →
    (s.lists k).mostRecentLeaveEvent = some ref ∨ emit = true ∧ ref = ⟨a,i⟩

variable {a : Agent} {i : Nat} {s t : State} {emit : Bool}

private theorem unchanged (events : t.syncs = s.syncs) (edges : t.edges = s.edges)
    (lists : ∀ k, (t.lists k).mostRecentLeaveEvent = (s.lists k).mostRecentLeaveEvent) :
    Extension a i s t false := by
  refine ⟨fun ref => by simp [events],?_,?_,?_,?_⟩
  · intro p q mem; rwa [edges]
  · intro p q mem; exact .inl (edges ▸ mem)
  · intro p p' q left _ fresh _
    exact False.elim (fresh (edges ▸ left))
  · intro k ref last; exact .inl ((lists k).symm.trans last)

private theorem acquire (s : State) (a : Agent) (i : Nat) (k : Key) :
    Extension a i s (s.enterCriticalSection a i k) (s.lists k).mostRecentLeaveEvent.isSome := by
  unfold State.enterCriticalSection
  cases prev : (s.lists k).mostRecentLeaveEvent with
  | none => exact unchanged rfl rfl (fun _ => rfl)
  | some prior =>
    have added {p q : Sync} (mem : (p,q) ∈ s.edges ++ [(prior,⟨a,i⟩)])
        (fresh : (p,q) ∉ s.edges) : (p,q) = (prior,⟨a,i⟩) :=
      List.mem_singleton.mp ((List.mem_append.mp mem).resolve_left fresh)
    refine ⟨?_,fun _ _ mem => List.mem_append_left _ mem,?_,?_,fun _ _ last => .inl last⟩
    · intro ref; simp
    · intro p q mem
      by_cases old : (p,q) ∈ s.edges
      · exact .inl old
      · cases added mem old
        exact .inr ⟨rfl,rfl,k,prev⟩
    · intro p p' q left right fresh fresh'
      exact congrArg Prod.fst ((added left fresh).trans (added right fresh').symm)

private theorem release (s : State) (a : Agent) (i : Nat) (k : Key) :
    Extension a i s (s.leaveCriticalSection a i k) true := by
  refine ⟨?_,fun _ _ mem => mem,fun _ _ mem => .inl mem,
    fun _ _ _ mem _ fresh _ => False.elim (fresh mem),?_⟩
  · intro ref; simp [State.leaveCriticalSection]
  · intro other ref last
    by_cases same : other = k
    · subst other
      exact .inr ⟨rfl,by simpa [State.leaveCriticalSection,State.modify,eq_comm] using last⟩
    · exact .inl (by simpa [State.leaveCriticalSection,State.modify,same] using last)

private theorem sleeping (ext : Extension a i s t emit) (value : Option Sleeping) :
    Extension a i s (t.setSleep a value) emit :=
  ⟨ext.syncs,ext.keep,ext.edges,ext.unique,ext.releases⟩

/-- Covers all operations including asynchronous expiry, notification,
publication of suspension with release, and re-entry after either wake
cause. No well-formedness assumption on the initial state is required. -/
theorem Step.extension {α : Type} {block : Bool} {op : Op α} {out : α}
    (step : Step a i block s op t out emit) : Extension a i s t emit := by
  cases step <;> try exact unchanged rfl rfl (fun _ => rfl)
  case enter => exact acquire _ _ _ _
  case resume => exact sleeping (acquire _ _ _ _) _
  case leave => exact release _ _ _ _
  case suspend => exact sleeping (release _ _ _ _) _
  all_goals
    refine unchanged rfl rfl ?_
    intro k
    simp only [State.addWaiter,State.removeWaiters,State.expire,State.removeWaiter,
      State.setWaiters,State.modify]
    split <;> subst_vars <;> rfl

end Ecma262.Memory.Waiters
