import Ecma262.Runtime.ExpressionCoverage.Atoms.Identifier
import Ecma262.Runtime.ExpressionCoverage.Atoms.Literal
import Checks.LiteralAudit

namespace Checks.AtomSupport
open Ecma262 Ecma262.Runtime Ecma262.Grammar Ecma262.Runtime.ExpressionCoverage
open Ecma262.Runtime.LiteralAudit (expressionCheck)
open Checks.AnnexC (escapedName escapedToken)
open Checks.LiteralAudit (big ten)

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

def context (r : Realm) (strict : Bool) : Context := ⟨r,{}, {}, {strict}⟩

theorem valid {ctx : Context} {x : Node}
    (ready : fullyRefined x = true)
    (ok : forEachWithMode ctx.cfg.strict x (expressionCheck ctx.cfg.moduleGoal ctx.web false) = .ok ()) :
    Valid ctx x := by
  refine ⟨ready,fun _ _ _ found query => ?_⟩
  have localOk := Runtime.AnnexC.checked_at ok found query
  unfold expressionCheck at localOk
  split at localOk
  · exact ⟨by assumption,localOk⟩
  · contradiction

theorem input_of_parse {ctx : Context} {k : NT} {tokens : Grammar.Stream}
    (p : Parse ctx.grammar k [] tokens) (mask : List Bool)
    (ok : Valid ctx (ASI.restoreSpans mask (root p))) :
    Input ctx k (ASI.restoreSpans mask (root p)) := by
  refine ⟨?_,ok⟩
  cases p with
  | call r on d checked last =>
    cases last
    simp only [root,List.append_nil]
    exact .make ⟨_,r,on,checked,d,rfl⟩ .unchanged mask

def escaped : Parse {} .IdentifierReference [] [escapedToken] := by
  refine .call (part := [escapedToken]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact .call (part := [escapedToken]) (ts := []) (r := ⟨[],_,.exclude ReservedWord⟩)
    (.head _) (by simp) (.token (t := escapedToken) (escapedName (rest := []) .done) .done) rfl .done

def arithmetic : Parse {} .Literal [] [big] :=
  .call (part := [big]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp)
    (.token (t := big) (JSONScript.Build.lexical ten _) .done) rfl .done

theorem escaped_input (r : Realm) (strict : Bool) :
    Input (context r strict) .IdentifierReference (ASI.restoreSpans [false] (root escaped)) :=
  input_of_parse (ctx := context r strict) escaped [false] (valid rfl (by cases strict <;> rfl))

theorem numeral_input (r : Realm) (strict : Bool) :
    Input (context r strict) .Literal (ASI.restoreSpans [false] (root arithmetic)) :=
  input_of_parse (ctx := context r strict) arithmetic [false] (valid rfl (by cases strict <;> rfl))

theorem escaped_eval (r : Realm) (strict : Bool) :
    let x := ASI.restoreSpans [false] (root escaped)
    Typed (context r strict) x ∧
    assignmentTargetType strict false x = (if strict then .invalid else .simple) ∧
    (ExpressionErrors.shape strict false x).restrictedDelete = true :=
  ⟨Atoms.identifier (escaped_input r strict),by cases strict <;> rfl,rfl⟩

theorem separator_bigint (r : Realm) (strict : Bool) :
    Typed (context r strict) (ASI.restoreSpans [false] (root arithmetic)) :=
  Atoms.literal (numeral_input r strict)

end Checks.AtomSupport
