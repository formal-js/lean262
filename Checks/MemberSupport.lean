import Ecma262.Runtime.ExpressionCoverage.Member
import Checks.AtomSupport
import Checks.ExpressionErrors
import Checks.SuperAudit

namespace Checks.MemberSupport
open Ecma262 Ecma262.Runtime Ecma262.Grammar Runtime.ExpressionCoverage
open Runtime.ExpressionCoverage.Member
open Checks.AtomSupport (input_of_parse valid)
open Checks.SuperAudit (property)
open Checks.ExpressionErrors (importMeta)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem leaf {ctx : Context} {x : Node}
    (h : x.children.all (fun n =>
      !(childKinds ++ [NT.Arguments,NT.TemplateLiteral]).any (fun j => n.symbol == some j) &&
      n.children.all (fun y => y.symbol != some .Expression)) = true) :
    Ready ctx x := by
  have absent (y) (mem : y ∈ x.children) (j) (m : j ∈ childKinds ++ [NT.Arguments,NT.TemplateLiteral])
      (p : Input ctx j y) : False := by
    have no := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h y mem)).1
    have used : (childKinds ++ [NT.Arguments,NT.TemplateLiteral]).any (fun j => y.symbol == some j) = true :=
      List.any_eq_true.mpr ⟨j,m,by simp [Ecma262.Runtime.ExpressionCoverage.Input.symbol_eq p]⟩
    simp [used] at no
  refine ⟨?_,?_,?_,?_⟩
  · exact fun y m j k p => (absent y m j (List.mem_append_left _ k) p).elim
  · exact fun y m p => (absent y m .Arguments (by decide) p).elim
  · exact fun _ _ _ m _ p => (absent _ m .TemplateLiteral (by decide) p).elim
  · intro y mem _ z nested p
    have no := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h y mem)).2 z nested
    simp [Ecma262.Runtime.ExpressionCoverage.Input.symbol_eq p] at no

def moduleCtx (r : Realm) : Context := ⟨r,{}, {},Checks.ModuleSyntax.cfg⟩
def strictCtx (r : Realm) : Context := ⟨r,{},Checks.ModuleSyntax.cfg,Checks.ModuleSyntax.cfg⟩

theorem moduleOnly (r : Realm) :
    Typed (moduleCtx r) (root importMeta) ∧
    ¬Input (AtomSupport.context r true) .ImportMeta (root importMeta) := by
  have inp : Input (moduleCtx r) .ImportMeta (root importMeta) :=
    input_of_parse (ctx := moduleCtx r) importMeta [] (valid rfl rfl)
  refine ⟨typed inp (by decide) (leaf rfl),fun p => ?_⟩
  have absurd : false = true := p.valid.here.1
  contradiction

theorem simpleSuper (r : Realm) :
    Typed (strictCtx r) (root property) ∧
    assignmentTargetType true false (root property) = .simple := by
  have inp : Input (strictCtx r) .MemberExpression (root property) :=
    input_of_parse (ctx := strictCtx r) property [] (valid rfl rfl)
  exact ⟨typed inp (by decide) (leaf rfl),rfl⟩

end Checks.MemberSupport
