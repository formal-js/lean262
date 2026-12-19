import Ecma262.Runtime.ExpressionCoverage.Primary
import Checks.AtomSupport
import Checks.RegExpLiteral
import Checks.Refinement

namespace Checks.PrimarySupport
open Ecma262 Ecma262.Runtime Ecma262.Grammar Ecma262.Runtime.ExpressionCoverage
open Checks.AtomSupport Checks.Refinement
open Checks.RegExpLiteral (groupNode emptyGroup noFlags)

set_option maxRecDepth 16384
set_option maxHeartbeats 2600000

def thisParse : Parse {} .PrimaryExpression [] [thisToken] :=
  .call (part := [thisToken]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := thisToken) rfl .done) rfl .done

theorem receiver (r : Realm) (strict : Bool) :
    Typed (context r strict) (ASI.restoreSpans [false] (root thisParse)) := by
  have p := input_of_parse (ctx := context r strict) thisParse [false]
    (valid rfl (by cases strict <;> rfl))
  apply Primary.typed p (by decide)
  intro y member j _ hp
  obtain ⟨_,_,_,rfl⟩ := hp.shape
  change Node.production j _ _ _ ∈ [.terminal [thisToken]] at member
  simp at member

theorem capturing_regexp (r : Realm) (strict : Bool) :
    RegExp.isValidRegularExpressionLiteral false groupNode ∧
    Typed (context r strict) (ASI.restoreSpans [false] groupNode) := by
  refine ⟨Checks.RegExpLiteral.captures_accepted,?_⟩
  have p := input_of_parse (ctx := context r strict)
    (Checks.RegExpLiteral.expression emptyGroup noFlags) [false] (valid rfl (by cases strict <;> rfl))
  apply Primary.typed p (by decide)
  intro y member j _ hp
  obtain ⟨_,_,_,rfl⟩ := hp.shape
  cases member with
  | tail _ bad => cases bad

def groupedThis := ASI.restoreSpans [false,false,false] (normalizeEquivalentCovers (root grouping))

theorem grouped_this (r : Realm) (strict : Bool) :
    Input (context r strict) .PrimaryExpression groupedThis ∧
    Typed (context r strict) groupedThis := by
  have p : Input (context r strict) .PrimaryExpression groupedThis :=
    ⟨Primary.fromParse grouping grouped_compatible.1.1 [false,false,false],
      valid rfl (by cases strict <;> rfl)⟩
  refine ⟨p,Primary.typed p (by decide) ?_⟩
  intro y mem j _ hy
  change y ∈ [Node.production .ParenthesizedExpression _ _ _] at mem
  obtain rfl := List.mem_singleton.mp mem
  have kind : j = .ParenthesizedExpression := by
    obtain ⟨_,_,_,eq⟩ := hy.shape
    exact (Node.production.inj eq).1.symm
  subst j
  apply Primary.typed hy (by decide)
  intro z mem k _ hz
  change z ∈ [Node.terminal [lp],Node.production .Expression _ _ _,Node.terminal [rp]] at mem
  obtain ⟨u,v,w,rfl⟩ := hz.shape
  simp only [List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq,or_false,false_or] at mem
  rw [mem]
  intro path tail
  exact ⟨({code := .this} : Syntax.Expr),by cases tail <;> rfl,rfl,rfl,rfl⟩

end Checks.PrimarySupport
