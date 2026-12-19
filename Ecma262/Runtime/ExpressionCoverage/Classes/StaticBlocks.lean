module

public import Ecma262.Runtime.ExpressionCoverage.Classes.StaticBlocks.Compiler

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Classes.StaticBlocks
open Grammar

variable {ctx : Context} {root x : Node}

/-- A class can contain arbitrarily many blocks, including blocks in
inner classes. The separate syntax test applies to each occurrence. -/
theorem blocks (ih : Smaller (strict ctx) root) (yes : Simple root) :
    Methods.Blocks (strict ctx) root := by
  intro x pos p path
  have tag : x.symbol = some .ClassStaticBlock := by obtain ⟨_,_,_,rfl⟩ := p.shape; rfl
  obtain ⟨code,proof⟩ := block p (yes _ pos tag) ((ready ih).below pos.position)
  exact ⟨_,proof.compiled path⟩

theorem absent (h : root.contains .ClassStaticBlock = false) : Simple root :=
  fun _ pos tag => False.elim (Bool.noConfusion (h.symm.trans (pos.position.contains tag)))

theorem Simple.down (h : Simple root) (loc : Within root x) : Simple x :=
  fun _ pos => h _ (loc.below pos)

end Ecma262.Runtime.ExpressionCoverage.Classes.StaticBlocks
