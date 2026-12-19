import Ecma262.Runtime.ExpressionCoverage.Arrow.Returns
import Checks.ArrowSupport
import Checks.SwitchAudit
import Checks.SimpleAudit

namespace Checks.ArrowReturns
open Ecma262 Ecma262.Grammar Ecma262.Runtime
open Checks.ClassSyntax (MatchNT binding bindingC semi)
open Checks.SwitchAudit (spaced spacedExpr)
open Checks.Arrow (lb rb arrow)
open Checks.SimpleAudit (ret)
open Checks.Refinement (asyncToken)
open Checks.AtomSupport (context input_of_parse valid)
open ExpressionCoverage (Input Typed)
open ExpressionCoverage.Arrow.Returns (plain)

set_option maxRecDepth 16384
set_option maxHeartbeats 2100000

def bare : MatchNT .ReturnStatement [ret,semi] := by
  intro ρ args rest out suffix more
  exact Derivation.call (part := [ret,semi]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (.word rfl .done)) rfl more

def value : MatchNT .ReturnStatement [ret,spaced,semi] := by
  intro ρ args rest out suffix more
  refine Derivation.call (part := [ret,spaced,semi]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl more
  exact .word rfl (.noLT rfl (spacedExpr (rest := semi :: rest) (.word rfl .done)))

def body {xs : Grammar.Stream} (stmt : MatchNT .ReturnStatement xs) :
    MatchNT .FunctionBody xs := by
  intro ρ args rest out suffix more
  refine Derivation.call (part := xs) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl more
  prefixRule xs leaving rest
  refine .take ?_
  iterate 2 prefixRule xs leaving rest
  refine Derivation.call (part := xs) (ts := rest) (r := ⟨[(.Return,true)],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (by simp; rfl) ?_ rfl .done
  exact stmt (rest := rest) .done

def regularTokens := [binding,arrow,lb,ret,spaced,semi,rb]

def ordinary : Parse {} .ArrowFunction [] regularTokens := by
  firstRule regularTokens
  refine Derivation.call (part := [binding]) (ts := [arrow,lb,ret,spaced,semi,rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (bindingC (rest := [arrow,lb,ret,spaced,semi,rb]) .done)
    rfl (.noLT rfl (.word rfl ?_))
  exact Derivation.call (part := [lb,ret,spaced,semi,rb]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word rfl (body value (rest := [rb]) (.word rfl .done))) rfl .done

def asyncTokens := [asyncToken,binding,arrow,lb,ret,semi,rb]

def asynchronous : Parse {} .AsyncArrowFunction [] asyncTokens := by
  firstRule asyncTokens
  refine .word rfl (.noLT rfl ?_)
  refine Derivation.call (part := [binding]) (ts := [arrow,lb,ret,semi,rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (bindingC (rest := [arrow,lb,ret,semi,rb]) .done)
    rfl (.noLT rfl (.word rfl ?_))
  refine Derivation.call (part := [lb,ret,semi,rb]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word rfl ?_) rfl .done
  exact Derivation.call (part := [ret,semi]) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (body bare (rest := [rb]) .done) rfl (.word rfl .done)

def mask := [false,false,false,false,false,true,false]
def normal := Grammar.ASI.restoreSpans mask (root ordinary)
def asyncTree := Grammar.ASI.restoreSpans mask (root asynchronous)

theorem shapes :
    [normal,asyncTree,Checks.ArrowSupport.direct,Checks.ArrowSupport.empty].all plain = true ∧
    ExpressionCoverage.Arrow.plain normal = false ∧
    ExpressionCoverage.Arrow.plain asyncTree = false ∧
    normal.span = [binding,arrow,lb,ret,spaced,rb] ∧
    asyncTree.span = [asyncToken,binding,arrow,lb,ret,rb] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem inputs (r : Realm) (strict : Bool) :
    Input (context r strict) .ArrowFunction normal ∧
    Input (context r strict) .AsyncArrowFunction asyncTree := by
  exact ⟨input_of_parse (ctx := context r strict) ordinary mask (valid rfl (by cases strict <;> rfl)),
    input_of_parse (ctx := context r strict) asynchronous mask (valid rfl (by cases strict <;> rfl))⟩

theorem translations (r : Realm) (strict : Bool) :
    Typed (context r strict) normal ∧ Typed (context r strict) asyncTree := by
  constructor <;> intro path tail <;> cases strict <;> exact ⟨_,rfl,rfl,rfl,rfl⟩

end Checks.ArrowReturns
