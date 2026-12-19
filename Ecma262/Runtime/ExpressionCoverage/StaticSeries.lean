module

public import Ecma262.Runtime.ExpressionCoverage.StaticSeries.Execution

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.StaticSeries
open Grammar SourceCode
open Classes (strict)

variable {ctx : Context} {root n : Node} {entry : Entry} {features : Features} {src : Source}

/-- All blocks are checked independently, including any classes nested
in a binding pattern or an initializer expression. -/
theorem blocks_of (h : Ready (strict ctx) root) (yes : Simple root) :
    Classes.Methods.Blocks (strict ctx) root := by
  intro x pos p path
  have tag : x.symbol = some .ClassStaticBlock := by obtain ⟨_,_,_,rfl⟩ := p.shape; rfl
  obtain ⟨code,proof⟩ := block p (yes _ pos tag) (h.below pos.position)
  exact ⟨_,proof.compiled path⟩

theorem blocks (ok : CheckedTree entry features src n) (loc : Within n root)
    (aligned : ctx.grammar = entry.config features) (ih : Smaller (strict ctx) root)
    (yes : Simple root) : Classes.Methods.Blocks (strict ctx) root :=
  blocks_of (ready ok loc aligned ih) yes

end Ecma262.Runtime.ExpressionCoverage.StaticSeries
