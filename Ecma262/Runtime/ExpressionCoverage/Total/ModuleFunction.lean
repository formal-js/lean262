module

public import Ecma262.Runtime.ExpressionCoverage.Total.Scripts
public import Ecma262.Runtime.ModuleCoverage.Fragment

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total
open Grammar ASI ScriptSyntax SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)
open FunctionLists

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Config} {k j : NT} {x y root : Node} {ctx : Context}
  {ts us vs : Grammar.Stream} {ρ σ τ : Env} {xs ys zs : List Node}
namespace Modules
open Nested (Site)
open SourceCode ExportAudit
variable {r : Realm} {opts : Options} {src : Source}

/-- A default export can omit its binding identifier. In both grammar
alternatives the penultimate child is still the appropriate body. -/
theorem declarationBodyAt (p : Retained c k (.production k ts ρ xs)) (kind : k ∈ StatementAudit.Hoistable.kinds) :
    ∃ j us σ ys, xs.reverse[1]? = some (.production j us σ ys) ∧
      j ∈ FunctionBody.kinds ∧ Retained c j (.production j us σ ys) := by
  simp only [StatementAudit.Hoistable.kinds,List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl
  all_goals
    obtain ⟨atoms,m,h⟩ := row p rfl (by decide)
    change atoms ∈ [_,_] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
  all_goals
    repeat' rcases h with _ | ⟨_,h⟩ | ⟨h⟩ | ⟨_,h⟩
    exact ⟨_,_,_,_,rfl,by decide,by assumption⟩

theorem function (site : Site ctx (.production k ts ρ xs)) (kind : k ∈ StatementAudit.Hoistable.kinds) :
    ModuleCoverage.Functions.Directive.function (.production k ts ρ xs) = true := by
  obtain ⟨_,p⟩ := generated site
  obtain ⟨j,us,σ,ys,pos,tag,ret⟩ := declarationBodyAt p kind
  have loc : Below (.production k ts ρ xs) (.production j us σ ys) :=
    child (List.mem_reverse.mp (List.mem_of_getElem? pos))
  have sub := site.down loc.position
  simp only [ModuleCoverage.Functions.Directive.function,ModuleCoverage.Functions.Directive.inspect,
    pos,Option.any_some]
  refine Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr kind,?_⟩
  refine bodyShape ret tag (nesting sub tag) ?_
  intro _ _ _ inside _ safe
  exact itemCoverage (sub.down inside) safe

theorem hoist (site : Site ctx (.production .HoistableDeclaration ts ρ xs)) :
    ModuleCoverage.Functions.Wrappers.hoist ModuleCoverage.Functions.Directive.function
      (.production .HoistableDeclaration ts ρ xs) = true := by
  obtain ⟨_,p⟩ := generated site
  obtain ⟨a,m,h⟩ := row p rfl (by decide)
  change a ∈ [_,_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  all_goals
    cases h with
    | call _ last =>
      cases last
      exact function (site.down ⟨[0],rfl⟩) (by decide)

end Modules
end Ecma262.Runtime.ExpressionCoverage.Total
