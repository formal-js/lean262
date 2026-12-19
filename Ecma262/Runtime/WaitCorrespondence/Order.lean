module

public import Ecma262.Runtime.WaitCorrespondence.Trace

@[expose] public section

namespace Ecma262.Runtime.WaitCorrespondence

/-- The list of steps still to be performed by a particular agent.
A global tick can consume one step or leave this agent alone. There is
no time bound on the number of intervening ticks. -/
structure Queue where
  left : Nat → List Entry
  tick : ∀ n, left n = left (n+1) ∨ ∃ e, left n = e :: left (n+1)
  complete : ∃ n, left n = []

namespace Queue
variable {q : Queue} {n m i j : Nat} {e f : Entry}

def performs (q : Queue) (n : Nat) (e : Entry) := q.left n = e :: q.left (n+1)
def ordinal (q : Queue) (n : Nat) := (q.left 0).length - (q.left n).length

theorem initial (q : Queue) (n : Nat) : ∃ xs, q.left 0 = xs ++ q.left n := by
  induction n with
  | zero => exact ⟨[],rfl⟩
  | succ n ih =>
    obtain ⟨xs,eq⟩ := ih
    rcases q.tick n with same|⟨e,more⟩
    · exact ⟨xs,by rw [← same,← eq]⟩
    · exact ⟨xs ++ [e],by rw [eq,more,List.append_assoc]; rfl⟩

theorem length (q : Queue) (n : Nat) : q.ordinal n + (q.left n).length = (q.left 0).length := by
  obtain ⟨xs,eq⟩ := q.initial n
  unfold ordinal
  rw [eq,List.length_append]
  omega

theorem advance (q : Queue) (n : Nat) :
    q.ordinal (n+1) = q.ordinal n ∨
      (q.ordinal (n+1) = q.ordinal n + 1 ∧ ∃ e, q.performs n e) := by
  have now := q.length n
  have next := q.length (n+1)
  rcases q.tick n with eq|⟨e,more⟩
  · rw [eq] at now; omega
  · rw [more,List.length_cons] at now
    exact .inr ⟨by omega,e,more⟩

theorem monotone (q : Queue) (le : n ≤ m) : q.ordinal n ≤ q.ordinal m := by
  induction le with
  | refl => exact .refl
  | @step m _ ih =>
    change q.ordinal n ≤ q.ordinal (m+1)
    rcases q.advance m with eq|⟨eq,_⟩ <;> omega

theorem performs.entry (p : q.performs n e) : (q.left 0)[q.ordinal n]? = some e := by
  obtain ⟨xs,eq⟩ := q.initial n
  have size : q.ordinal n = xs.length := by
    unfold ordinal
    rw [eq,List.length_append]
    omega
  rw [size,eq,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,p]
  rfl

theorem performs.strict (p : q.performs n e) (lt : n < m) : q.ordinal n < q.ordinal m := by
  have now := q.length n
  have next := q.length (n+1)
  rw [p,List.length_cons] at now
  have le := q.monotone (n := n+1) lt
  omega

theorem ordered (left : q.performs n e) (_right : q.performs m f) :
    q.ordinal n < q.ordinal m ↔ n < m := by
  exact ⟨fun lt => Nat.lt_of_not_ge (fun le => Nat.not_lt_of_ge (q.monotone le) lt),
    left.strict⟩

theorem occurrence (hit : (q.left 0)[i]? = some e) :
    ∃ n, q.performs n e ∧ q.ordinal n = i ∧
      ∀ m f, q.performs m f → q.ordinal m = i → m = n ∧ f = e := by
  have bound := (List.getElem?_eq_some_iff.mp hit).choose
  obtain ⟨last,empty⟩ := q.complete
  have reach : i < q.ordinal last := by simp [ordinal,empty,bound]
  have crossed : ∃ n, q.ordinal n = i ∧ ∃ f, q.performs n f := by
    clear empty
    induction last with
    | zero => simp [ordinal] at reach
    | succ n ih =>
      rcases q.advance n with eq|⟨eq,move⟩
      · exact ih (by omega)
      · by_cases lt : i < q.ordinal n
        · exact ih lt
        exact ⟨n,by omega,move⟩
  obtain ⟨n,idx,f,step⟩ := crossed
  have seen := step.entry
  rw [idx,hit] at seen
  cases seen
  refine ⟨n,step,idx,fun m f other same => ?_⟩
  have otherHit := other.entry
  rw [same,hit] at otherHit
  refine ⟨?_,(Option.some.inj otherHit).symm⟩
  rcases Nat.lt_trichotomy m n with lt|eq|gt
  · have := other.strict lt; omega
  · exact eq
  · have := step.strict gt; omega

end Queue
end Ecma262.Runtime.WaitCorrespondence
