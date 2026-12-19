module

public import Ecma262.Grammar.Chart.Prefix.Graph
public import Std.Data.HashSet.Basic
import Std.Data.HashSet

@[expose] public section

namespace Ecma262.Grammar.Chart.Graph

variable {α : Type} {edge : α → α → Prop} {hit : α → Prop} {root : α}

/-- Only the component reachable from the starting point needs a finite
cover. No finiteness assumption is imposed on the point type itself. -/
def Covered (edge : α → α → Prop) (root : α) : Prop :=
  ∃ xs : List α, root ∈ xs ∧ ∀ x ∈ xs, ∀ y, edge x y → y ∈ xs

namespace Covered

def Bounded (cover : Covered edge root) (todo : List (Work edge hit root)) : Prop :=
  ∀ item ∈ todo, item.val ∈ cover.choose

theorem extend (cover : Covered edge root) {item : Work edge hit root} {todo}
    (inside : cover.Bounded (item::todo)) (a : Expansion edge hit item.val) :
    cover.Bounded (a.push item.property ++ todo) := by
  intro queued member
  rcases List.mem_append.mp member with added|old
  · obtain ⟨y,_,rfl⟩ := List.mem_map.mp added
    exact cover.choose_spec.2 _ (inside item (.head _)) y.val
      ((a.exactNeighbors _).mp y.property)
  · exact inside queued (.tail _ old)

variable [BEq α] [Hashable α]

/-- This number appears only in the termination proof. The executable
search never enumerates the finite cover or traverses unvisited points. -/
noncomputable def remaining (cover : Covered edge root) (seen : Std.HashSet α) : Nat :=
  (cover.choose.filter (fun x => decide (x ∉ seen))).length

theorem decreases [LawfulBEq α] (cover : Covered edge root) (seen : Std.HashSet α)
    {x : α} (inside : x ∈ cover.choose) (fresh : x ∉ seen) :
    cover.remaining (seen.insert x) < cover.remaining seen := by
  have split :
      cover.choose.filter (fun y => decide (y ∉ seen.insert x)) =
      (cover.choose.filter (fun y => decide (y ∉ seen))).filter (fun y => !(x == y)) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro y _
    apply Bool.eq_iff_iff.mpr
    simp [Std.HashSet.mem_insert]
  unfold remaining
  rw [split]
  exact List.length_filter_lt_length_iff_exists.mpr ⟨x,by simp [fresh,inside],by simp⟩

end Covered

variable [BEq α] [Hashable α] [LawfulBEq α]

/-- The same depth-first worklist and negative certificate as search.
A duplicate shortens the worklist, and a new expansion removes at least
one point from the unseen portion of the cover, regardless of how many
duplicates or cyclic successors are enqueued. -/
def walk (expand : (x : α) → Except Empty (Expansion edge hit x)) (root : α)
    (cover : Covered edge root) (seen : Std.HashSet α) (todo : List (Work edge hit root))
    (inv : Invariant edge hit root seen todo) (inside : cover.Bounded todo) :
    Decidable (Path edge hit root) :=
  match todo with
  | [] => .isFalse (complete inv)
  | item::more =>
    if old : item.val ∈ seen then
      walk expand root cover seen more (skip inv old) (fun x m => inside x (.tail _ m))
    else
      match expand item.val with
      | .error impossible => nomatch impossible
      | .ok a =>
        match a.now with
        | .isTrue yes => .isTrue (item.property (.found yes))
        | .isFalse no =>
          walk expand root cover (seen.insert item.val) (a.push item.property ++ more)
            (extend inv a no) (cover.extend inside a)
termination_by (cover.remaining seen,todo.length)
decreasing_by
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · exact Prod.Lex.left _ _ (cover.decreases seen (inside item (.head _)) old)

def decideCovered (expand : (x : α) → Except Empty (Expansion edge hit x)) (root : α)
    (cover : Covered edge root) : Decidable (Path edge hit root) :=
  walk expand root cover {} [⟨root,id⟩] (by simp [Invariant])
    (by simp [Covered.Bounded,cover.choose_spec.1])

end Ecma262.Grammar.Chart.Graph
