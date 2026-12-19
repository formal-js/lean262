module

public import Ecma262.Runtime.ExpressionCoverage.Total.Site
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Arrow

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total
open Grammar ASI ArrowAudit FunctionLists
open StatementAudit.Bindings (Retained)
open Nested (Site)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {ctx : Context} {k : NT} {x : Node} {ts : Grammar.Stream} {ρ : Env} {xs : List Node}

/-- Recover the ordinary parameter list, direct async binding, or supplemental
async head using the configuration of the source that was actually parsed. -/
private theorem arrowForm {c : Config} (p : Retained c k x)
    (complete : fullyRefined x = true) (kind : k ∈ Arrow.kinds) : HasShape k x := by
  cases p with
  | make lic step mask =>
    rw [fullyRefined_restore] at complete
    obtain ⟨_,mem,_,_,d,rfl⟩ := lic
    simp only [Arrow.kinds,List.mem_cons,List.not_mem_nil,or_false] at kind
    rcases kind with rfl|rfl
    · exact generated_ordinary mem d step complete mask
    · exact generated_async mem d step complete mask

private theorem arrowOfShape (p : Site ctx x) (shape : HasShape k x)
    (below : ∀ {us σ ys}, Below x (.production .StatementListItem us σ ys) →
      Labels.inspect .nesting (.production .StatementListItem us σ ys) {} = false →
      Nested.accepts (.production .StatementListItem us σ ys) = true) :
    FunctionLists.arrows x = true := by
  obtain ⟨head,params,b,form⟩ := shape
  cases form.bodyForm with
  | expr => cases form <;> rfl
  | @block l u span env f _ _ =>
    have loc : Below x (f.node (blockGoal (k == .AsyncArrowFunction))) := by
      have mem : block (k == .AsyncArrowFunction) span env l f u ∈ x.children := by
        cases form <;> simp [Node.children,block]
      exact (child mem).position.child (.tail _ (.head _))
    have sub := p.down loc.position
    obtain ⟨_,gen⟩ := generated sub
    have kind : blockGoal (k == .AsyncArrowFunction) ∈ FunctionBody.kinds := by
      cases k == .AsyncArrowFunction <;> decide
    have test := bodyShape (test := Nested.accepts) gen kind (nesting sub kind)
      (fun item _ => below ⟨loc.position.trans item,Nat.lt_of_le_of_lt item.le loc.smaller⟩)
    cases form <;> exact test

/-- Every actual arrow production passes the independent function-body
test once the proper statement list items with valid jump nesting do. -/
theorem arrows (p : Site ctx (.production k ts ρ xs)) (kind : k ∈ Arrow.kinds)
    (below : ∀ {us σ ys}, Below (.production k ts ρ xs) (.production .StatementListItem us σ ys) →
      Labels.inspect .nesting (.production .StatementListItem us σ ys) {} = false →
      Nested.accepts (.production .StatementListItem us σ ys) = true) :
    FunctionLists.arrows (.production k ts ρ xs) = true := by
  obtain ⟨_,gen⟩ := generated p
  apply arrowOfShape p (arrowForm gen ?_ kind) below
  obtain ⟨_,_,_,_,ok,found,_,_⟩ := p
  exact complete_at ok.complete found

end Ecma262.Runtime.ExpressionCoverage.Total
