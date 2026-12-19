module

public import Ecma262.Grammar.Chart.Refine.Total.Choices

@[expose] public section

namespace Ecma262.Grammar.Chart
namespace Refinement.Total

/-- Structural descent through an existing tree. Replacements use
their own height, since reparsing can introduce a deeper syntax tree. -/
def traverse (c : Config) (fast : Nat) (reparse : Replace) : Nat → Visit
  | 0, _ => []
  | n+1, .production nt ts env xs =>
    ((choices c fast reparse (traverse c fast reparse n) nt env xs).map
      (Node.production nt ts env)).filter fullyRefined
  | _+1, .terminal ts => [.terminal ts].filter fullyRefined
  | _+1, .token nt t xs => [.token nt t xs].filter fullyRefined

theorem traverse_exact {c : Config} {reparse : Replace} {b : Nat}
    (valid : Correct c b reparse) (fast n : Nat) (raw : Node)
    (deep : height raw ≤ n) (small : budget raw ≤ b) :
    Exact c (traverse c fast reparse n) raw := by
  induction n generalizing raw with
  | zero => exact False.elim ((Nat.not_le.mpr (height_pos raw)) deep)
  | succ n ih =>
    intro y
    cases raw with
    | terminal | token =>
      rw [traverse,List.mem_filter,List.mem_singleton]
      constructor
      · rintro ⟨rfl,ready⟩; exact ⟨.unchanged,ready⟩
      · rintro ⟨h,ready⟩; cases h; exact ⟨rfl,ready⟩
    | production nt ts env xs =>
      rw [height,Nat.succ_le_succ_iff] at deep
      rw [budget,Nat.max_le] at small
      have below : Below c (traverse c fast reparse n) xs := fun x mem =>
        ih x (Nat.le_trans (height_le mem) deep) (Nat.le_trans (budget_le mem) small.2)
      rw [traverse,List.mem_filter]
      constructor
      · rintro ⟨m,ok⟩
        exact ⟨(choices_iff valid below small.2 ok).mp m,ok⟩
      · rintro ⟨h,ok⟩
        exact ⟨(choices_iff valid below small.2 ok).mpr h,ok⟩

def replacements (c : Config) (fast : Nat) (visit : Visit) : Replace :=
  fun nt args x => (totalParses c nt args x.span fast).val.flatMap fun d => visit (root d)

theorem replacements_correct {c : Config} {visit : Visit} {b : Nat} (fast : Nat)
    (ih : ∀ raw, budget raw ≤ b → Exact c visit raw) :
    Correct c (b+1) (replacements c fast visit) := by
  intro nt tag args x shorter y
  have ready (d : Parse c nt args x.span) : Exact c visit (root d) :=
    ih _ (Nat.le_trans (replacement_bound tag d) (Nat.le_of_lt_succ shorter))
  unfold replacements Expansion
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨d,_,ok⟩
    exact ⟨d,(ready d y).mp ok⟩
  · rintro ⟨d,ok⟩
    exact ⟨d,(totalParses c _ _ _ fast).property d,(ready d y).mpr ok⟩

/-- Ordinary descent and supplemental descent have separate structural
bounds. The zero case never needs a replacement, by cover_budget. -/
def all (c : Config) (fast : Nat) : Nat → Visit
  | 0, raw => traverse c fast (fun _ _ _ => []) (height raw) raw
  | b+1, raw =>
    traverse c fast (replacements c fast (all c fast b)) (height raw) raw

theorem all_exact (c : Config) (fast b : Nat) (raw : Node) (small : budget raw ≤ b) :
    Exact c (all c fast b) raw := by
  induction b generalizing raw with
  | zero =>
    intro y
    rw [all]
    exact traverse_exact (fun _ _ _ impossible => by omega) fast _ _ (Nat.le_refl _) small y
  | succ b ih =>
    intro y
    rw [all]
    exact traverse_exact (replacements_correct fast ih) fast _ _ (Nat.le_refl _) small y

end Refinement.Total
open Refinement.Total

/-- Enumerate all legal outcomes for an arbitrary raw syntax tree.
The chart fuel only controls the fast path of totalParses. The two
bounds governing tree traversal are proved sufficient for all outcomes. -/
def totalRefinements (c : Config) (raw : Node) (fastFuel : Nat := 200000) :
    {xs : List Node // ∀ tree, tree ∈ xs ↔ FullyRefines c raw tree} :=
  ⟨all c fastFuel (budget raw) raw,all_exact c fastFuel _ raw (Nat.le_refl _)⟩

theorem totalRefinements_empty (c : Config) (raw : Node) (fastFuel : Nat) :
    (totalRefinements c raw fastFuel).val = [] ↔ Supplemental.Exhausted c raw := by
  rw [Supplemental.exhausted_iff,List.eq_nil_iff_forall_not_mem]
  simp only [(totalRefinements c raw fastFuel).property,not_exists]

def decideRefinement (c : Config) (raw : Node) (fastFuel : Nat := 200000) :
    Decidable (∃ tree, FullyRefines c raw tree) := by
  match h : (totalRefinements c raw fastFuel).val with
  | [] => exact .isFalse (Supplemental.exhausted_iff.mp
      ((totalRefinements_empty c raw fastFuel).mp h))
  | x::_ => exact .isTrue ⟨x,((totalRefinements c raw fastFuel).property _).mp
      (by rw [h]; exact .head _)⟩

end Ecma262.Grammar.Chart
