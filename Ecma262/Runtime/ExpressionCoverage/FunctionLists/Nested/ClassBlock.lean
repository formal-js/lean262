module

public import Ecma262.Runtime.ExpressionCoverage.StaticSeries.Resources.Class
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested.ClassMethod

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested
open Grammar SourceCode AnnexC StrictMode ScriptSyntax LoopAudit
open StatementAudit
open LegacyAudit (Pass)
open Flow (Aligned AtMode outer)
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000
variable {ctx : Context} {x y n root : Node} {f : ParameterAudit.Frame} {path : List Nat}
  {entry : Entry} {src : Source} {d : Hoistable.Form}
open ExpressionCoverage.Classes (strict)
open StaticSeries (Ready)
open StaticSeries.Resources (additional extended)
open Objects (Gives)

private theorem lift_block (h : walk x = true) (tag : blockItems itemTag x = true) :
    extended x = true := by
  unfold blockItems at tag
  split at tag
  · have code := sub h (by decide) (.tail _ (.tail _ (.head _)))
    have list := sub (sub code (by decide) (.head _)) (by decide) (.head _)
    exact lift_items list tag
  · contradiction

theorem classBlock (site : Site (strict ctx) x) (s : Directive.Supply (strict ctx) x)
    (input : Input (strict ctx) .ClassStaticBlock x) (h : walk x = true)
    (ready : Supplied (strict ctx) accepts x) (path : List Nat) :
    ∃ m, Gives (strict ctx) path x (.member m) := by
  have check := (peel h (by rw [input.tag]; decide)).1
  unfold memberCheck at check
  rw [input.tag] at check
  rcases Bool.or_eq_true_iff.mp check with basic|more
  · have checks : StaticSeries.Checked x := by
      obtain ⟨_,_,_,_,ok,found,_,_⟩ := site
      exact StaticSeries.lexical_checked ok ⟨_,found⟩
    obtain ⟨_,done⟩ := StaticSeries.block input basic ⟨s.toSupply,checks⟩
    exact ⟨_,done.compiled path⟩
  · obtain ⟨_,done⟩ := additional input (lift_block h more) ready site
    exact ⟨_,done.compiled path⟩

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested
