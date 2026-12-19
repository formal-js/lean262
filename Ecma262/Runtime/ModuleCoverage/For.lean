module

public import Ecma262.Runtime.ModuleCoverage.For.Strong

@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.For
open Grammar SourceCode ScriptSyntax ExportAudit
open ExpressionCoverage (Within)

set_option maxRecDepth 8192

variable {r : Realm} {opts : Options} {src : Source} {n : Node}
    {a : Article} {articles : List Article} {i : Nat}

theorem ready (ok : Accepted .module (sourceFeatures r opts) src n)
    (doc : Document n articles) (member : (a,i) ∈ articles.zipIdx)
    (supply : Operands.Supply r opts n) (test : supported a.node = true) : Ready r opts i a := by
  obtain ⟨⟨_,item⟩,position⟩ := Expressions.at_item doc member
  have pos : Within n a.node := ⟨_,position⟩
  cases item with
  | imported => contradiction
  | exported decl => cases decl <;> contradiction
  | ordinary =>
    simp only [Article.node,supported] at test
    split at test
    · rename_i eq
      cases eq
      have inner := (strong ok supply (pos.child (.head _)).position test).closed
      exact ⟨⟨_,_,_,rfl⟩,(inner.wrap (by decide)).statement ok pos rfl⟩
    · contradiction

end Ecma262.Runtime.ModuleCoverage.For
