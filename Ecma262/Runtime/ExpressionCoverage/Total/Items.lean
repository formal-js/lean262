module

public import Ecma262.Runtime.ExpressionCoverage.Total.Statements

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total
open Grammar ASI ScriptSyntax SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)
open FunctionLists

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Config} {k j : NT} {x y root : Node} {ctx : Context}
  {ts us vs : Grammar.Stream} {ρ σ τ : Env} {xs ys zs : List Node}
open Nested (Site)

theorem entered (ready : Cleared ctx) : ∀ x, Site ctx x → Shorter x := by
  intro x site a α zs q pos safe off plain
  exact tree ready (site.down pos.position) safe off plain

theorem item {ts : Stream} {ρ : Env} {xs : List Node}
    (ready : Cleared ctx) (site : Site ctx (.production .StatementListItem ts ρ xs))
    (safe : Labels.inspect .nesting (.production .StatementListItem ts ρ xs) {} = false) :
    Nested.accepts (.production .StatementListItem ts ρ xs) = true := by
  have given : SmallerItems (.production .StatementListItem ts ρ xs) := by
    intro t e cs pos valid
    exact item ready (site.down pos.position) valid
  have special : Nested.special (.production .StatementListItem ts ρ xs) = true →
      Nested.accepts (.production .StatementListItem ts ρ xs) = true := by
    intro yes
    exact Bool.or_eq_true_iff.mpr (.inr (Bool.or_eq_true_iff.mpr
      (.inl (Bool.and_eq_true_iff.mpr ⟨yes,specialChildren site given yes⟩))))
  have pass := entry site safe rfl (entered ready _ site)
  obtain ⟨_,p⟩ := generated site
  obtain ⟨a,m,h⟩ := row p rfl (by decide)
  change a ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl <;> cases h <;> rename_i last <;> cases last <;>
    rw [traverses,Flow.treeUsing] at pass
  · rcases Bool.or_eq_true_iff.mp pass with stmt|added
    · have done := check site given
      rw [Nested.checked_eq] at done
      have all := (Bool.and_eq_true_iff.mp done).2
      exact Bool.or_eq_true_iff.mpr (.inr (Bool.or_eq_true_iff.mpr
        (.inr (Bool.and_eq_true_iff.mpr ⟨stmt,all⟩))))
    · exact special added
  · rcases Bool.or_eq_true_iff.mp pass with old|added
    · apply Bool.or_eq_true_iff.mpr
      left
      exact Bool.or_eq_true_iff.mpr (.inr (by
        simp only [Flow.treeWith,Flow.treeUsing,old,Bool.true_or]))
    · exact special added
termination_by sizeOf (.production .StatementListItem ts ρ xs : Node)
decreasing_by exact pos.smaller

theorem allItems (ready : Cleared ctx) (site : Site ctx x) : SmallerItems x :=
  fun pos valid => item ready (site.down pos.position) valid

theorem expressions (ready : Cleared ctx) (site : Site ctx x) : Script.covers x = true :=
  coverage site (allItems ready site)

theorem control (ready : Cleared ctx) (site : Site ctx (.production .Statement ts ρ xs))
    (safe : Labels.inspect .nesting (.production .Statement ts ρ xs) {} = false)
    (plain : isLabelledFunction (.production .Statement ts ρ xs) = false) :
    Nested.control (.production .Statement ts ρ xs) = true :=
  Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr
    ⟨tree ready site safe rfl plain,check site (allItems ready site)⟩))

end Ecma262.Runtime.ExpressionCoverage.Total
