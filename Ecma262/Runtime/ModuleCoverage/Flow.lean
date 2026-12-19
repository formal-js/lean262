module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested.Control
public import Ecma262.Runtime.ModuleCoverage.Bindings.Wrappers
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow

@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Flow
open Grammar SourceCode ScriptSyntax ExportAudit ExpressionCoverage FunctionLists

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {n x : Node} {src : Source}

def supported : Node → Bool
  | .production .StatementListItem _ _ [s@(.production .Statement ..)] =>
    FunctionLists.Nested.control s
  | _ => false

theorem body {ts : Grammar.Stream} {ρ : Env} {xs : List Node} (ok : Accepted .module (sourceFeatures r opts) src n)
    (supply : Operands.Supply r opts n) (pos : Within n (.production .Statement ts ρ xs))
    (test : FunctionLists.Nested.control (.production .Statement ts ρ xs) = true) : Bindings.Body r opts (.production .Statement ts ρ xs) := by
  have s : ParameterOperands.Supply (Expressions.context r opts) n :=
    ParameterOperands.supply ok.parsed (.self _) (fun y loc => supply y loc.position) rfl
  intro path
  obtain ⟨_,found⟩ := id pos
  obtain ⟨p,run,info⟩ := FunctionLists.Nested.branch (ctx := Expressions.context r opts)
    (ExpressionCoverage.Directive.Supply.inherited (ctx := Expressions.context r opts) s)
    (FunctionLists.Nested.moduleSite (path := []) ok rfl Operands.aligned)
    pos (Expressions.valid ok found) test path false
  exact ⟨p,run,info.clear rfl⟩

theorem ready {a : Article} {articles : List Article} {i : Nat}
    (ok : Accepted .module (sourceFeatures r opts) src n)
    (doc : Document n articles) (member : (a,i) ∈ articles.zipIdx)
    (supply : Operands.Supply r opts n) (test : supported a.node = true) : Ready r opts i a := by
  obtain ⟨⟨_,item⟩,found⟩ := Expressions.at_item doc member
  have pos : Within n a.node := ⟨_,found⟩
  cases item with
  | imported => contradiction
  | exported decl => cases decl <;> contradiction
  | ordinary =>
    simp only [Article.node,supported] at test
    split at test
    · rename_i eq
      cases eq
      have inner := body ok supply (pos.child (.head _)).position test
      exact ⟨⟨_,_,_,rfl⟩,(Bindings.Body.wrap inner (by decide)).statement ok pos rfl⟩
    · contradiction

end Ecma262.Runtime.ModuleCoverage.Flow
