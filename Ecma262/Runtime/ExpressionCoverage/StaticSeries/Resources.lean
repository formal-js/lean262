module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested.Compiler
public import Ecma262.Runtime.ExpressionCoverage.Classes.Methods.Static
public import Ecma262.Runtime.ExpressionCoverage.StaticSeries.Resources.Class

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.StaticSeries.Resources
open Grammar SourceCode
open Classes (strict)

variable {ctx : Context} {root n : Node} {entry : Entry} {features : Features} {src : Source}

theorem blocks_of (h : Ready (strict ctx) root) (yes : Simple root)
    (auth : FunctionLists.Nested.Site (strict ctx) root) :
    Classes.Methods.Blocks (strict ctx) root := by
  intro x pos p path
  rcases Bool.or_eq_true_iff.mp (yes _ pos p.tag) with basic|added
  · obtain ⟨_,proof⟩ := StaticSeries.block p basic (h.below pos.position)
    exact ⟨_,proof.compiled path⟩
  · obtain ⟨_,proof⟩ := additional p added
      (FunctionLists.Nested.supplied (Directive.Supply.inherited (h.below pos.position).toSupply)
        (auth.down pos.position)) (auth.down pos.position)
    exact ⟨_,proof.compiled path⟩

theorem blocks (ok : CheckedTree entry (sourceFeatures ctx.realm ctx.opts) src n)
    (loc : Within n root) (aligned : ctx.grammar = entry.config (sourceFeatures ctx.realm ctx.opts))
    (ih : Smaller (strict ctx) root) (yes : Simple root)
    (tag : root.symbol = some .ClassExpression ∨ root.symbol = some .ClassDeclaration)
    (same : FunctionLists.Flow.Aligned (strict ctx) entry) :
    Classes.Methods.Blocks (strict ctx) root := by
  apply blocks_of (ready ok loc aligned ih) yes
  obtain ⟨_,found⟩ := loc
  exact ⟨_,_,_,_,ok,found,(fun _ => Classes.Methods.class_mode found tag _ _),same⟩

end Ecma262.Runtime.ExpressionCoverage.StaticSeries.Resources
