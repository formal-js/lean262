module

public import Ecma262.Runtime.ExpressionCoverage.Total.Site
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Functions

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total
open Grammar ASI ScriptSyntax SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)
open FunctionLists

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Config} {k : NT} {x : Node} {ctx : Context}
  {ts : Grammar.Stream} {ρ : Env} {xs : List Node}

/-- For both alternatives of all four expression productions, the
penultimate child is the body, including the wrapper if present. -/
theorem functionBodyAt (p : Retained c k (.production k ts ρ xs)) (kind : k ∈ Functions.kinds) :
    ∃ j us σ ys, xs.reverse[1]? = some (.production j us σ ys) ∧
      j ∈ FunctionBody.kinds ∧ Retained c j (.production j us σ ys) := by
  simp only [Functions.kinds,List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl
  all_goals
    obtain ⟨atoms,m,h⟩ := row p rfl (by decide)
    change atoms ∈ [_,_] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
  all_goals
    repeat' rcases h with _ | ⟨_,h⟩ | ⟨h⟩ | ⟨_,h⟩
    exact ⟨_,_,_,_,rfl,by decide,by assumption⟩

/-- Body coverage follows from jump checks on this function and
the induction hypothesis at strictly smaller statement list items. -/
theorem functions (site : Nested.Site ctx (.production k ts ρ xs)) (kind : k ∈ Functions.kinds)
    (ih : ∀ {us σ ys}, Below (.production k ts ρ xs) (.production .StatementListItem us σ ys) →
      Labels.inspect .nesting (.production .StatementListItem us σ ys) {} = false →
      Nested.accepts (.production .StatementListItem us σ ys) = true) :
    FunctionLists.expression (.production k ts ρ xs) = true := by
  obtain ⟨_,p⟩ := generated site
  obtain ⟨j,us,σ,ys,pos,tag,ret⟩ := functionBodyAt p kind
  have loc : Below (.production k ts ρ xs) (.production j us σ ys) :=
    child (List.mem_reverse.mp (List.mem_of_getElem? pos))
  unfold FunctionLists.expression
  simp only [Node.symbol,Node.children,pos,Option.any_some]
  refine Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr kind,?_⟩
  refine bodyShape ret tag (nesting (site.down loc.position) tag) ?_
  intro _ _ _ inside _
  exact ih ⟨loc.position.trans inside,Nat.lt_of_le_of_lt inside.le loc.smaller⟩

end Ecma262.Runtime.ExpressionCoverage.Total
