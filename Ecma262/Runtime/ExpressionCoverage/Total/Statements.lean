module

public import Ecma262.Runtime.ExpressionCoverage.Total.Iteration
public import Ecma262.Runtime.ExpressionCoverage.Total.Leaves
public import Ecma262.Runtime.ExpressionCoverage.Total.Labelled
public import Ecma262.Runtime.ExpressionCoverage.Total.Selection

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
variable {l : Labels.Context}

theorem breakable (ready : Cleared ctx)
    (site : Site ctx (.production .Statement ts ρ [.production .BreakableStatement us σ xs]))
    (safe : Labels.inspect .nesting (.production .Statement ts ρ [.production .BreakableStatement us σ xs]) l = false)
    (off : l.inSwitch = false)
    (ih : Shorter (.production .Statement ts ρ [.production .BreakableStatement us σ xs])) :
    traverses l (.production .Statement ts ρ [.production .BreakableStatement us σ xs]) = true := by
  obtain ⟨_,p⟩ := generated (site.down ⟨[0],rfl⟩)
  obtain ⟨a,m,h⟩ := row p rfl (by decide)
  change a ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl <;> cases h <;> rename_i last <;> cases last
  · exact iteration site safe off ih
  · exact selection ready site safe ih

theorem classify (ready : Cleared ctx)
    (site : Site ctx (.production .Statement ts ρ xs))
    (safe : Labels.inspect .nesting (.production .Statement ts ρ xs) l = false)
    (off : l.inSwitch = false) (plain : isLabelledFunction (.production .Statement ts ρ xs) = false)
    (ih : Shorter (.production .Statement ts ρ xs)) :
    traverses l (.production .Statement ts ρ xs) = true := by
  obtain ⟨_,p⟩ := generated site
  obtain ⟨a,m,h⟩ := row p rfl (by decide)
  change a ∈ [_,_,_,_,_,_,_,_,_,_,_,_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases h <;> rename_i last <;> cases last
  all_goals first
    | exact leaf site (by decide) safe off
    | exact block site safe off ih
    | exact Branches.tree site safe off ih
    | exact breakable ready site safe off ih
    | exact withStatement site safe off plain ih
    | exact labelled site safe off plain ih
    | exact protectedRegion site safe off ih

theorem tree {l : Labels.Context} {ts : Stream} {ρ : Env} {xs : List Node} (ready : Cleared ctx)
    (site : Site ctx (.production .Statement ts ρ xs))
    (safe : Labels.inspect .nesting (.production .Statement ts ρ xs) l = false)
    (off : l.inSwitch = false) (plain : isLabelledFunction (.production .Statement ts ρ xs) = false) :
    traverses l (.production .Statement ts ρ xs) = true := by
  apply classify ready site safe off plain
  intro a α ys q pos valid no good
  exact tree (l := q) ready (site.down pos.position) valid no good
termination_by sizeOf (.production .Statement ts ρ xs : Node)
decreasing_by exact pos.smaller

end Ecma262.Runtime.ExpressionCoverage.Total
