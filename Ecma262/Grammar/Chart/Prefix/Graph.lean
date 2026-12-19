module
public import Std.Data.HashSet.Basic
import Std.Data.HashSet


@[expose] public section

namespace Ecma262.Grammar.Chart.Graph

/-- Existence of a finite path from a start point to a successful test. -/
inductive Path {α : Type} (edge : α → α → Prop) (hit : α → Prop) : α → Prop where
  | found (ok : hit x) : Path edge hit x
  | next (move : edge x y) (tail : Path edge hit y) : Path edge hit x

variable {α : Type} {edge : α → α → Prop} {hit : α → Prop} {root x : α}

/-- A work item carries its return path as a proof, erased at runtime. -/
abbrev Work (edge : α → α → Prop) (hit : α → Prop) (root : α) :=
  {x : α // Path edge hit x → Path edge hit root}

structure Expansion (edge : α → α → Prop) (hit : α → Prop) (x : α) where
  now : Decidable (hit x)
  neighbors : List α
  exactNeighbors : ∀ y, y ∈ neighbors ↔ edge x y

def Expansion.push (a : Expansion edge hit x) (back : Path edge hit x → Path edge hit root) :
    List (Work edge hit root) :=
  a.neighbors.attach.map fun y => ⟨y.val,fun h => back (.next ((a.exactNeighbors _).mp y.property) h)⟩

theorem Expansion.queued (a : Expansion edge hit x)
    (back : Path edge hit x → Path edge hit root) (move : edge x y) :
    y ∈ (a.push back).map Subtype.val := by
  simpa [push,List.map_map,Function.comp_def] using (a.exactNeighbors y).mpr move

variable [BEq α] [Hashable α] [LawfulBEq α]

/-- A closed set certifies that all finite paths fail, including
paths of arbitrarily large depth through cycles. -/
def Invariant (edge : α → α → Prop) (hit : α → Prop) (root : α)
    (seen : Std.HashSet α) (todo : List (Work edge hit root)) :=
  let known := fun p => p ∈ seen ∨ p ∈ todo.map Subtype.val
  known root ∧ ∀ x ∈ seen, ¬ hit x ∧ ∀ y, edge x y → known y

omit [LawfulBEq α] in
theorem complete (inv : Invariant edge hit root seen []) : ¬Path edge hit root := by
  simp only [Invariant,List.map_nil,List.not_mem_nil,or_false] at inv
  suffices ∀ p, Path edge hit p → p ∈ seen → False from fun h => this root h inv.1
  intro p h
  induction h with
  | found ok => exact fun mem => (inv.2 _ mem).1 ok
  | next move _ ih => exact fun mem => ih ((inv.2 _ mem).2 _ move)

omit [LawfulBEq α] in
theorem skip {todo : List (Work edge hit root)} {item : Work edge hit root}
    (inv : Invariant edge hit root seen (item::todo)) (old : item.val ∈ seen) :
    Invariant edge hit root seen todo := by
  have mono : ∀ p, p ∈ seen ∨ p ∈ (item::todo).map Subtype.val →
      p ∈ seen ∨ p ∈ todo.map Subtype.val := by
    intro p h
    simp only [List.map_cons,List.mem_cons] at h
    rcases h with m|rfl|m
    · exact .inl m
    · exact .inl old
    · exact .inr m
  exact ⟨mono _ inv.1,fun p hp => ⟨(inv.2 p hp).1,fun y e => mono _ ((inv.2 p hp).2 y e)⟩⟩

theorem extend {todo : List (Work edge hit root)} {item : Work edge hit root}
    (inv : Invariant edge hit root seen (item::todo)) (a : Expansion edge hit item.val)
    (miss : ¬ hit item.val) :
    Invariant edge hit root (seen.insert item.val) (a.push item.property ++ todo) := by
  have mono : ∀ p, p ∈ seen ∨ p ∈ (item::todo).map Subtype.val →
      p ∈ seen.insert item.val ∨ p ∈ (a.push item.property ++ todo).map Subtype.val := by
    intro p h
    simp only [List.map_cons,List.mem_cons] at h
    simp only [Std.HashSet.mem_insert,beq_iff_eq,List.map_append,List.mem_append]
    grind
  refine ⟨mono _ inv.1,?_⟩
  intro p hp
  simp only [Std.HashSet.mem_insert,beq_iff_eq] at hp
  rcases hp with rfl|mem
  · refine ⟨miss,fun y e => .inr ?_⟩
    rw [List.map_append]
    exact List.mem_append_left _ (a.queued _ e)
  · exact ⟨(inv.2 p mem).1,fun y e => mono _ ((inv.2 p mem).2 y e)⟩

variable {ε : Type}

def search (expand : (x : α) → Except ε (Expansion edge hit x)) (exhausted : ε)
    (root : α) : Nat → (seen : Std.HashSet α) → (todo : List (Work edge hit root)) →
      Invariant edge hit root seen todo → Except ε (Decidable (Path edge hit root))
  | _, _, [], inv => .ok (.isFalse (complete inv))
  | 0, _, _::_, _ => .error exhausted
  | fuel+1, seen, item::todo, inv =>
    if old : item.val ∈ seen then search expand exhausted root fuel seen todo (skip inv old)
    else do
      let a ← expand item.val
      match a.now with
      | .isTrue yes => return .isTrue (item.property (.found yes))
      | .isFalse no =>
        search expand exhausted root fuel (seen.insert item.val) (a.push item.property ++ todo)
          (extend inv a no)

def decidePath (expand : (x : α) → Except ε (Expansion edge hit x)) (exhausted : ε)
    (root : α) (fuel : Nat) : Except ε (Decidable (Path edge hit root)) :=
  search expand exhausted root fuel {} [⟨root,id⟩] (by simp [Invariant])

end Ecma262.Grammar.Chart.Graph
