import Ecma262.Runtime.ExpressionCoverage.Functions.Returns
import Checks.FunctionSupport
import Checks.SimpleAudit
import Ecma262.Runtime.ModuleCoverage.Expressions.Address

namespace Checks.FunctionReturnSupport
open Ecma262 Ecma262.Grammar Ecma262.Runtime Runtime.ExpressionCoverage
open Checks.AtomSupport (input_of_parse valid)
open Checks.ClassSyntax (MatchNT)
open Checks.Generators (asyncTok fn star lp rp lb rb)
open Checks.PatternAudit (spacedThis)
open Checks.SimpleAudit (ret)
open Grammar.ASI (semi)

set_option maxRecDepth 16384
set_option maxHeartbeats 2800000

def bare : MatchNT .ReturnStatement [ret,semi] := by
  intro ρ args rest out body next
  exact Derivation.call (part := [ret,semi]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (.word rfl .done)) rfl next

def value : MatchNT .ReturnStatement [ret,spacedThis,semi] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [ret,spacedThis,semi]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word rfl (.noLT rfl ?_)) rfl next
  refine Derivation.call (part := [spacedThis]) (ts := semi::rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  iterate 20 prefixRule [spacedThis] leaving (semi::rest)
  exact .word (t := spacedThis) rfl .done

variable {ts : Grammar.Stream}

def body (statement : MatchNT .ReturnStatement ts) : MatchNT .FunctionBody ts := by
  intro ρ args rest out atoms next
  refine Derivation.call (part := ts) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  prefixRule ts leaving rest
  refine .take ?_
  iterate 2 prefixRule ts leaving rest
  refine Derivation.call (part := ts) (ts := rest) (r := ⟨[(.Return,true)],_,.always⟩)
    (by iterate 8 apply List.Mem.tail
        exact .head _) ?_ (statement .done) rfl .done
  intro p b mem
  simp at mem
  obtain ⟨rfl,rfl⟩ := mem
  rfl

def ordinaryTokens (ts : Grammar.Stream) := [fn,lp,rp,lb] ++ ts ++ [rb]
def ordinary (statement : MatchNT .ReturnStatement ts) :
    Parse {} .FunctionExpression [] (ordinaryTokens ts ++ []) := by
  firstRule (ordinaryTokens ts)
  rw [List.append_nil]
  refine .word (t := fn) rfl (.skip (.word (t := lp) rfl ?_))
  refine Derivation.call (part := []) (ts := rp :: lb :: (ts ++ [rb])) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl (.word rfl (.word rfl ?_))
  exact body statement (rest := [rb]) (.word rfl .done)

def asyncGenTokens (ts : Grammar.Stream) := [asyncTok,fn,star,lp,rp,lb] ++ ts ++ [rb]
def asyncGen (statement : MatchNT .ReturnStatement ts) :
    Parse {} .AsyncGeneratorExpression [] (asyncGenTokens ts ++ []) := by
  firstRule (asyncGenTokens ts)
  rw [List.append_nil]
  refine .word (t := asyncTok) rfl (.noLT rfl (.word (t := fn) rfl
    (.word (t := star) rfl (.skip (.word (t := lp) rfl ?_)))))
  refine Derivation.call (part := []) (ts := rp :: lb :: (ts ++ [rb])) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl (.word rfl (.word rfl ?_))
  exact Derivation.call (part := ts) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (body statement (rest := [rb]) .done) rfl (.word rfl .done)

theorem casesOfReturn :
    Functions.Returns.plain (root (ordinary bare)) = true ∧
    Functions.Returns.plain (root (ordinary value)) = true ∧
    Functions.Returns.plain (root (asyncGen bare)) = true ∧
    Functions.Returns.plain (root (asyncGen value)) = true ∧
    Functions.Returns.plain (root Checks.FunctionSupport.withRest) = true ∧
    Functions.Returns.simple (root Checks.FunctionDefinitionAudit.asynchronous) = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩


private theorem input {ctx : Context} (d : Parse ctx.grammar k [] ts) (ok : Valid ctx (root d)) :
    Input ctx k (root d) := by
  have eq := ModuleCoverage.Expressions.unmasked (root d)
  have h := input_of_parse (ctx := ctx) d [] (eq.symm ▸ ok)
  rw [eq] at h
  exact h

theorem typed (r : Realm) (strict : Bool) :
    let ctx := Checks.AtomSupport.context r strict
    Typed ctx (root (ordinary value)) ∧ Typed ctx (root (asyncGen bare)) ∧
      Typed ctx (root (asyncGen value)) := by
  intro ctx
  refine ⟨?_,?_,?_⟩
  · have p : Input ctx .FunctionExpression (root (ordinary value)) :=
      input (ctx := ctx) (ordinary value) (valid rfl (by unfold ctx; cases strict <;> rfl))
    exact Functions.Returns.typed_empty_params p (by decide) (by unfold ctx; cases strict <;> rfl) rfl rfl
  · have p : Input ctx .AsyncGeneratorExpression (root (asyncGen bare)) :=
      input (ctx := ctx) (asyncGen bare) (valid rfl (by unfold ctx; cases strict <;> rfl))
    exact Functions.Returns.typed_empty_params p (by decide) (by unfold ctx; cases strict <;> rfl) rfl rfl
  · have p : Input ctx .AsyncGeneratorExpression (root (asyncGen value)) :=
      input (ctx := ctx) (asyncGen value) (valid rfl (by unfold ctx; cases strict <;> rfl))
    exact Functions.Returns.typed_empty_params p (by decide) (by unfold ctx; cases strict <;> rfl) rfl rfl

end Checks.FunctionReturnSupport
