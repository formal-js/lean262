module

public import Ecma262.Grammar.Chart.Prefix.Graph
public import Std.Data.HashSet.Basic
import Std.Data.HashSet

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart.Graph

variable {α ε : Type} {edge : α → α → Prop} {hit : α → Prop} [BEq α] [LawfulBEq α]

private theorem same_search (expand : (x : α) → Except ε (Expansion edge hit x))
    (exhausted : ε) (root : α) (fuel : Nat) {a b : Hashable α}
    (s : @Std.HashSet α _ a) (t : @Std.HashSet α _ b)
    (todo : List (Work edge hit root))
    (hs : @Invariant α _ a edge hit root s todo)
    (ht : @Invariant α _ b edge hit root t todo)
    (same : ∀ x, x ∈ s ↔ x ∈ t) :
    @search α edge hit _ a _ ε expand exhausted root fuel s todo hs =
      @search α edge hit _ b _ ε expand exhausted root fuel t todo ht := by
  induction fuel generalizing s t todo with
  | zero => cases todo <;> rfl
  | succ fuel ih =>
    cases todo with
    | nil => rfl
    | cons x xs =>
      simp only [search]
      by_cases mem : x.val ∈ s
      · rw [dite_eq_left mem,dite_eq_left ((same _).mp mem)]
        exact ih _ _ _ _ _ same
      rw [dite_eq_right mem,dite_eq_right (mt (same _).mpr mem)]
      cases result : expand x.val with
      | error => rfl
      | ok step =>
        simp only [bind,Except.bind]
        split
        · rfl
        · apply ih
          intro y
          simp only [Std.HashSet.mem_insert,same]

/-- Hashing affects only the representation of the visited set. Every
query makes the same decisions in the same order, including failures
of individual expansion calls and budget exhaustion. -/
theorem same_decision (expand : (x : α) → Except ε (Expansion edge hit x))
    (exhausted : ε) (root : α) (fuel : Nat) (a b : Hashable α) :
    @decidePath α edge hit _ a _ ε expand exhausted root fuel =
      @decidePath α edge hit _ b _ ε expand exhausted root fuel := by
  apply same_search
  intro x
  simp

end Ecma262.Grammar.Chart.Graph
