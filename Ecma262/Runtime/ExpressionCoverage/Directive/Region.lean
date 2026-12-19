module

public import Ecma262.Runtime.ExpressionCoverage.Directive.Base

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Directive
open Grammar SourceCode AnnexC StrictMode
open Classes (strict)

variable {ctx : Context} {n x y : Node}

theorem Supply.inherited (s : ParameterOperands.Supply (strict ctx) x) :
    Supply (strict ctx) x :=
  ⟨s,fun _ seen _ b => s.smaller _ (seen.within.below b)⟩

theorem of_class (loc : Within n x)
    (tag : x.symbol = some .ClassExpression ∨ x.symbol = some .ClassDeclaration) : Enters n x := by
  obtain ⟨_,found⟩ := loc
  exact ⟨_,found,Classes.Methods.class_mode found tag⟩

/-- Once a strict region begins, the mode at every descendant agrees
with the configuration used to translate its expressions. -/
theorem Enters.site (h : Enters n x) (below : Below x y) :
    ∃ path, occurrence n path = some y ∧ atPath (scriptIsStrict n) n path = some true := by
  obtain ⟨_,found,on⟩ := h
  obtain ⟨_,sub⟩ := below.position
  exact ⟨_,occurrence_append found sub,extend found sub _ _ (on _ _)⟩

end Ecma262.Runtime.ExpressionCoverage.Directive
