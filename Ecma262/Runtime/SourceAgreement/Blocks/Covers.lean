module

public import Ecma262.Runtime.SourceAgreement.Blocks.Projection

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Blocks
open Grammar Sequence

inductive Clear : Shape → Prop
  | terminal : Clear (.terminal n)
  | production (member : nt ∈ relevant) (below : ∀ x ∈ xs, Clear x) :
      Clear (.production nt e xs)

private theorem Clear.single (h : Clear x) (member : nt ∈ relevant) :
    Clear (.production nt e [x]) :=
  .production member (by simpa using h)

private theorem Clear.item (h : Clear x) : Clear (Sequence.item m a x) := by
  have s : Clear (branch .StatementListItem a [branch .Statement a [x]]) :=
    (h.single (by decide)).single (by decide)
  cases m
  · exact s
  · exact s.single (by decide)

private theorem Clear.group (h : ∀ y ∈ inside, Clear y) : Clear (Sequence.group a inside) := by
  unfold Sequence.group branch
  apply Clear.single _ (by decide)
  refine .production (by decide) ?_
  intro y m
  rcases List.mem_append.mp m with pre|last
  · rcases List.mem_cons.mp pre with rfl|mem
    · exact .terminal
    · exact h _ mem
  cases List.mem_singleton.mp last
  exact .terminal

private theorem Clear.snoc (h : ∀ y ∈ previous, Clear y) (i : Clear child) :
    ∀ x ∈ append m a previous child, Clear x := by
  have below : ∀ x ∈ previous ++ [Sequence.item m a child], Clear x := by
    intro x mem
    rcases List.mem_append.mp mem with pre|last
    · exact h _ pre
    cases List.mem_singleton.mp last
    exact i.item
  intro x mem
  cases List.mem_singleton.mp mem
  cases m <;> exact .production (by decide) below

private theorem clear_list (s : Sequence) (m a : Bool) : ∀ x ∈ render m a s, Clear x := by
  induction s generalizing m with
  | nil => simp [render]
  | semi _ ih =>
    exact Clear.snoc (ih m) (Clear.terminal.single (by decide))
  | block _ _ prev inner => exact Clear.snoc (prev m) (Clear.group (inner false))

private theorem clear_root (p : Parse c goal [] ts) (ok : punctuation ts)
    (entry : goal = .Script ∨ goal = .Module) : Clear (shape (root p)) := by
  obtain ⟨x,_,eq⟩ := top p ok entry
  rw [eq]
  have rootMem : (if (goal == .Module) = true then NT.Module else .Script) ∈ relevant := by
    split <;> decide
  refine .production rootMem ?_
  by_cases e : x = .nil
  · subst x; simp [contents,render]
  rw [contents_eq e]
  intro y m
  cases List.mem_singleton.mp m
  exact .production (by split <;> decide) (clear_list x _ _)

private theorem Clear.kind (h : Clear (shape (.production nt ts e xs))) : nt ∈ relevant := by
  rw [shape_production] at h
  cases h with
  | production mem _ => exact mem

private theorem Clear.children (h : Clear (shape (.production nt ts e xs))) :
    ∀ x ∈ xs, Clear (shape x) := by
  rw [shape_production] at h
  cases h with
  | production _ each => exact fun x m => each _ (List.mem_map_of_mem m)

private theorem no_assignment (member : nt ∈ relevant) :
    Supplemental.assignmentContext nt before lhs after ≠ true := by
  simp only [relevant,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Supplemental.assignmentContext]

/-- No supplemental replacement is possible in this family, even though
the relation also allows arbitrary reflexive and child refinements. -/
private theorem no_cover (r : Refines c x y) (ok : Clear (shape x)) : x = y := by
  induction r using Refines.rec (motive_2 := fun xs ys _ =>
      (∀ x ∈ xs, Clear (shape x)) → xs = ys) with
  | unchanged => rfl
  | production _ ih => rw [ih ok.children]
  | grouping | arrow | awaitUsing | asyncArrow | awaitExpression | callMember =>
    have bad := ok.kind
    exact False.elim ((by decide : ¬ _ ∈ relevant) bad)
  | assignment _ _ yes _ _ _ _ _ => exact False.elim (no_assignment ok.kind yes)
  | nil => rfl
  | cons _ _ head tail =>
    rename_i each
    rw [head (each _ (.head _)),tail (fun x m => each _ (.tail _ m))]

theorem unchanged (p : Parse c goal [] ts) (ok : punctuation ts)
    (entry : goal = .Script ∨ goal = .Module) (r : Refines c (root p) x) :
    root p = x := no_cover r (clear_root p ok entry)

end Ecma262.Runtime.SourceAgreement.Blocks
