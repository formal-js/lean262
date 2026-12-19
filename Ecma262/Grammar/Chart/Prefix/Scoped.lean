module

public import Ecma262.Grammar.Chart.Prefix.Graph
public import Std.Data.HashSet.Basic
import Std.Data.HashSet

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart.Graph

variable {α ε : Type} {edge : α → α → Prop} {hit : α → Prop} {root x : α}
variable {scope : α → Prop}

theorem ready {item : Work edge hit root} {todo : List (Work edge hit root)}
    (a : Expansion edge hit item.val)
    (closed : ∀ x y, scope x → edge x y → scope y)
    (ok : ∀ w ∈ item :: todo, scope w.val) :
    ∀ w ∈ a.push item.property ++ todo, scope w.val := by
  intro w mem
  rcases List.mem_append.mp mem with next|tail
  · apply closed item.val _ (ok item (by simp))
    apply (a.exactNeighbors _).mp
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp next
    exact y.property
  · exact ok w (.tail _ tail)

variable [BEq α] [Hashable α] [LawfulBEq α]

/-- All work items inherit any predicate closed under graph edges.
Expansion can use that evidence without testing the predicate again. -/
def searchWithin (closed : ∀ x y, scope x → edge x y → scope y)
    (expand : (x : α) → scope x → Except ε (Expansion edge hit x)) (exhausted : ε)
    (root : α) : Nat → (seen : Std.HashSet α) → (todo : List (Work edge hit root)) →
      Invariant edge hit root seen todo → (∀ w ∈ todo, scope w.val) →
      Except ε (Decidable (Path edge hit root))
  | _, _, [], inv, _ => .ok (.isFalse (complete inv))
  | 0, _, _::_, _, _ => .error exhausted
  | fuel+1, seen, item::todo, inv, ok =>
    if old : item.val ∈ seen then
      searchWithin closed expand exhausted root fuel seen todo (skip inv old)
        (fun w mem => ok w (.tail _ mem))
    else do
      let a ← expand item.val (ok item (.head _))
      match a.now with
      | .isTrue yes => return .isTrue (item.property (.found yes))
      | .isFalse no =>
        searchWithin closed expand exhausted root fuel (seen.insert item.val) (a.push item.property ++ todo)
          (extend inv a no) (ready a closed ok)

theorem searchWithin_eq (closed : ∀ x y, scope x → edge x y → scope y)
    (expand : (x : α) → scope x → Except ε (Expansion edge hit x))
    (plain : (x : α) → Except ε (Expansion edge hit x))
    (same : ∀ x h, expand x h = plain x)
    (exhausted : ε) (root : α) (fuel : Nat) (seen : Std.HashSet α)
    (todo : List (Work edge hit root)) (inv : Invariant edge hit root seen todo)
    (ok : ∀ w ∈ todo, scope w.val) :
    searchWithin closed expand exhausted root fuel seen todo inv ok =
      search plain exhausted root fuel seen todo inv := by
  induction fuel generalizing seen todo with
  | zero => cases todo <;> rfl
  | succ fuel ih =>
    cases todo with
    | nil => rfl
    | cons item todo =>
      simp only [searchWithin,search,same]
      split
      · exact ih _ _ _ _
      cases result : plain item.val with
      | error => rfl
      | ok a =>
        simp only [Bind.bind,Except.bind]
        cases a with
        | mk now neighbors law =>
          cases now <;> first | rfl | apply ih

end Ecma262.Grammar.Chart.Graph
