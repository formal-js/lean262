module

public import Ecma262.Runtime.EnumerationAudit.Results

@[expose] public section

namespace Ecma262.Runtime.Enumeration

variable {δ : Dispatch} {h final : Heap} {f g : Frontier}

theorem Process.retains (step : Process δ h f final g) (waiting : k ∈ f.ready) :
    k ∈ g.ready := by
  cases step <;> try exact waiting
  case descriptor =>
    unfold Frontier.process
    split
    · exact waiting
    · simp only
      split
      · exact .tail _ waiting
      · exact waiting

theorem Process.history (step : Process δ h f final g) : g.delivered = f.delivered := by
  cases step <;> try rfl
  case descriptor => unfold Frontier.process; split <;> rfl

theorem Answer.retains (answer : Answer δ h f final g result) (waiting : k ∈ f.ready) :
    result = some k ∨ k ∈ g.ready := by
  induction answer with
  | more step _ ih => exact ih (step.retains waiting)
  | done _ _ empty => simp [empty] at waiting
  | emit ready =>
    simp only [ready,List.mem_append,List.mem_cons] at waiting
    rcases waiting with left|same|right
    · exact .inr (List.mem_append_left _ left)
    · exact .inl (congrArg some same.symm)
    · exact .inr (List.mem_append_right _ right)

theorem Answer.exhausted (answer : Answer δ h f final g none) :
    f.ready = [] ∧ g.ready = [] ∧ g.current = none ∧ g.unprocessed = none := by
  suffices empty : g.ready = [] ∧ g.current = none ∧ g.unprocessed = none by
    refine ⟨?_,empty⟩
    cases pending : f.ready with
    | nil => rfl
    | cons k rest =>
      have impossible := answer.retains (k := k) (by rw [pending]; exact .head _)
      simp [empty.1] at impossible
  generalize eq : (none : Option JSString) = result at answer
  induction answer with
  | more _ _ ih => exact ih eq
  | done endChain noKeys noReady => exact ⟨noReady,endChain,noKeys⟩
  | emit => contradiction

theorem Answer.history (answer : Answer δ h f final g result) :
    g.delivered = result.toList ++ f.delivered := by
  induction answer with
  | more step _ ih => rw [ih,step.history]
  | done | emit => rfl

theorem initial_safe (state : ForInIterator) (immediate : state.buffered = none) :
    (resumeFrontier state).Safe := by simp [resumeFrontier,immediate,Frontier.Safe]

theorem switch_preserves (state : ForInIterator) (immediate : state.buffered = none) :
    (resumeFrontier state).current = state.object ∧
    (resumeFrontier state).unprocessed =
      (if state.objectVisited then some state.remaining else none) ∧
    (∀ k, k ∈ (resumeFrontier state).visited ↔ k ∈ state.visited) ∧
    (resumeFrontier state).ready = [] := by
  simp [resumeFrontier,immediate]

end Ecma262.Runtime.Enumeration
