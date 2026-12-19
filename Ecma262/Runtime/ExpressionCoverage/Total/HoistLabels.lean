module

public import Ecma262.Runtime.ExpressionCoverage.Total.Hoist

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total.Hoist
open Grammar ASI ScriptSyntax SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)
open FunctionLists
open Nested (Site)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Config} {k j : NT} {x y : Node} {ctx : Context}
  {ts us vs ws : Grammar.Stream} {ρ σ τ υ : Env} {xs ys zs : List Node}

/-- A positive IsLabelledFunction at Statement forces the actual
LabelledStatement production. A nested function in an arbitrary
subexpression cannot witness this syntax-directed predicate. -/
theorem starts (p : Retained c .Statement (.production .Statement ts ρ xs))
    (yes : isLabelledFunction (.production .Statement ts ρ xs) = true) :
    ∃ us σ ys, xs = [.production .LabelledStatement us σ ys] ∧
      Retained c .LabelledStatement (.production .LabelledStatement us σ ys) := by
  obtain ⟨atoms,m,h⟩ := row p rfl (by decide)
  change atoms ∈ [_,_,_,_,_,_,_,_,_,_,_,_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    cases h with
    | call inner rest =>
      cases rest
      first | contradiction | exact ⟨_,_,_,rfl,inner⟩

/-- The label delimiter is the actual colon from the generated row.
Each intervening LabelledItem preserves the query until the final,
named FunctionDeclaration. -/
theorem chain {ts : Grammar.Stream} {ρ : Env} {xs : List Node}
    (site : Site ctx (.production .Statement ts ρ xs))
    (yes : isLabelledFunction (.production .Statement ts ρ xs) = true) :
    Nested.chain (.production .Statement ts ρ xs) = true := by
  obtain ⟨_,p⟩ := generated site
  obtain ⟨_,_,_,rfl,lab⟩ := starts p yes
  obtain ⟨slots,mem,r⟩ := row lab rfl (by decide)
  cases List.mem_singleton.mp mem
  cases r with | call _ r =>
  cases r with | word colon r =>
  cases r with | call item r =>
  cases r
  obtain ⟨atoms,m,h⟩ := row item rfl (by decide)
  change atoms ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h with | call _ last =>
    cases last
    have next := site.down ⟨[0,2,0],rfl⟩
    rw [Nested.chain.eq_def]
    refine Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr colon,chain next ?_⟩
    change ((false || (false || ((false || (isLabelledFunction _ || false)) || false))) || false) = true at yes
    simpa only [Bool.or_false,Bool.false_or] using yes
  · cases h with | call _ last =>
    cases last
    rw [Nested.chain.eq_def]
    exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr colon,
      directHeader (site.down ⟨[0,2],rfl⟩) (.inr rfl) (.head _)⟩
termination_by sizeOf xs
decreasing_by subst_vars; simp; omega

theorem labelled (site : Site ctx (.production .StatementListItem ts ρ [.production .Statement us σ ys]))
    (yes : isLabelledFunction (.production .Statement us σ ys) = true) :
    Nested.labelled (.production .StatementListItem ts ρ [.production .Statement us σ ys]) = true :=
  chain (site.down ⟨[0],rfl⟩) yes

end Ecma262.Runtime.ExpressionCoverage.Total.Hoist
