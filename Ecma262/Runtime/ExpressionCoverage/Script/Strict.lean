module

public import Ecma262.Runtime.ExpressionCoverage.Script.Definitions

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Script
open Grammar SourceCode StrictMode AnnexC
open Classes (strict)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r : Realm} {opts : ScriptSyntax.Options} {src : Source} {n x : Node}

theorem strict_methods (ok : Accepted .script (sourceFeatures r opts) src n)
    (test : covers n = true) (loc : Within n x)
    (tag : x.symbol = some .ClassExpression ∨ x.symbol = some .ClassDeclaration)
    (ih : Smaller (strict (script r opts n)) x) :
    Classes.Methods.Ready (strict (script r opts n)) x := by
  intro z sub method
  obtain ⟨_,found,q⟩ := Classes.Methods.method_site loc tag sub
  exact FunctionLists.method_script method ok found q (Classes.Methods.alignment aligned)
    (Directive.Supply.inherited (ctx := script r opts n)
      (ParameterOperands.supply ok.parsed (loc.trans sub.position)
        (fun _ b => ih _ (sub.position.below b)) rfl)) (methods test loc z sub method.tag)

/-- A class or a directive prologue can begin a strict region in an
otherwise non-strict script. Induction in that region uses its actual
strictness at every subsequent definition, even inside computed keys. -/
theorem strict_support (ok : Accepted .script (sourceFeatures r opts) src n)
    (test : covers n = true) (region : Directive.Enters n x) :
    Smaller (strict (script r opts n)) x := by
  have loc := region.within
  intro child below
  apply solved
  intro y pos ih
  have here := below.position.trans pos
  have atY : Below x y := ⟨here,Nat.lt_of_le_of_lt pos.le below.smaller⟩
  have whereIs := loc.trans here
  have same := Classes.Methods.alignment (aligned (r := r) (opts := opts) (n := n))
  refine components ih ?_ ?_ ?_
  · intro p
    refine Objects.typed p ⟨fun z sub => (ih z sub).get (by decide),?_⟩
    intro z sub method _ _
    obtain ⟨addr,found,q⟩ := region.site (here.below sub)
    exact FunctionLists.method_script method ok found q same
      (Directive.Supply.inherited (ctx := script r opts n)
        (ParameterOperands.supply ok.parsed (whereIs.trans sub.position)
          (fun _ b => ih _ (sub.position.below b)) rfl)) (methods test whereIs z sub method.tag)
  · intro p
    exact Classes.Methods.of_methods p (CheckedTree.of_accepted ok) whereIs ih
      (strict_methods ok test whereIs (.inl p.tag) ih)
      (StaticSeries.Resources.blocks (ctx := script r opts n) (CheckedTree.of_accepted ok) whereIs rfl ih (blocks test whereIs)
        (.inl p.tag) (Classes.Methods.alignment aligned))
  · intro k m p
    obtain ⟨_,found,q⟩ := region.site atY
    exact functional ok test whereIs ⟨_,found,.inr q⟩ same
      (Directive.Supply.inherited (ctx := script r opts n)
        (ParameterOperands.supply ok.parsed whereIs ih rfl)) m p

theorem class_support (ok : Accepted .script (sourceFeatures r opts) src n)
    (test : covers n = true) (loc : Within n x)
    (tag : x.symbol = some .ClassExpression ∨ x.symbol = some .ClassDeclaration) :
    Smaller (strict (script r opts n)) x :=
  strict_support ok test (Directive.of_class loc tag)

theorem parameters (ok : Accepted .script (sourceFeatures r opts) src n)
    (test : covers n = true) (loc : Within n x) (ih : Smaller (script r opts n) x) :
    Directive.Supply (script r opts n) x :=
  ⟨ParameterOperands.supply ok.parsed loc ih (Bool.or_false _),
   fun _ on => strict_support ok test (Directive.Enters.trans loc on)⟩

end Ecma262.Runtime.ExpressionCoverage.Script
