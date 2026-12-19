import Ecma262.Runtime.ExpressionCoverage.Functions.Module
import Ecma262.Runtime.ModuleCoverage.Expressions.Input
import Checks.FunctionSupport
import Checks.SimpleAudit

namespace Checks.ModuleFunctionExpr
open Ecma262 Grammar SourceCode Runtime Runtime.AnnexC StrictMode ScriptSyntax ExpressionCoverage
open Checks.Declarations (fn lp rp lb rb awaitTok)
open Runtime.ModuleCoverage.Expressions

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

/-- At any corresponding module occurrence the expression translation
is available at every base path, including those used for module exports. -/
theorem compiled {r : Realm} {opts : Options} {src : Source} {n : Node}
    {k : NT} {ts : Grammar.Stream} {ρ : Env} {xs : List Node} {path : List Nat}
    (ok : Accepted .module (sourceFeatures r opts) src n)
    (found : occurrence n path = some (.production k ts ρ xs))
    (m : k ∈ Functions.kinds)
    (ih : Smaller (context r opts) (.production k ts ρ xs))
    (yes : Functions.Returns.simple (.production k ts ρ xs) = true)
    (base : List Nat) :
    ∃ e, translateBody r (ModuleBody.cfg r) opts (.production k ts ρ xs) base = .ok (.expr e) ∧
      Metadata (context r opts) (.production k ts ρ xs) e :=
  translated ok found (Functions.typed_module (ModuleCoverage.Expressions.input ok found) m
    ok found (AnnexC.inherited found false) rfl ih yes) base

def cfg := Entry.module.config {}
def namedTokens := [fn,awaitTok,lp,rp,lb,rb]
def named : Parse cfg .FunctionExpression [] namedTokens := by
  refine Derivation.call (part := namedTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := fn) rfl (.take ?_)) rfl .done
  refine Derivation.call (part := [awaitTok]) (ts := [lp,rp,lb,rb]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) (.word rfl .done) rfl (.word rfl ?_)
  refine Derivation.call (part := []) (ts := [rp,lb,rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl (.word rfl (.word rfl ?_))
  refine Derivation.call (part := []) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  exact Derivation.call (part := []) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.skip .done) rfl .done

/-- The grammar admits the name. In a module, the BindingIdentifier
check excludes it even though the body and parameters are both empty. -/
theorem module_name :
    Functions.Returns.simple (root named) = true ∧
    validExpressions cfg false (root named) = .error .syntaxError ∧
    validExpressions {strict := true} false (root named) = .ok () ∧
    checkFunction cfg (root named) = .error .syntaxError :=
  ⟨rfl,rfl,rfl,rfl⟩

open Checks.PatternAudit (spacedThis)
open Checks.SimpleAudit (ret)
open Grammar.ASI (semi)

def tokens := [fn,lp,rp,lb,ret,spacedThis,semi,rb]
def returned (r : Realm) : Parse (ModuleBody.cfg r) .FunctionExpression [] tokens := by
  firstRule tokens
  refine .word (t := fn) rfl (.skip (.word (t := lp) rfl ?_))
  refine Derivation.call (part := []) (ts := [rp,lb,ret,spacedThis,semi,rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl (.word rfl (.word rfl ?_))
  refine Derivation.call (part := [ret,spacedThis,semi]) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  prefixRule [ret,spacedThis,semi] leaving [rb]
  refine .take ?_
  iterate 2 prefixRule [ret,spacedThis,semi] leaving [rb]
  refine Derivation.call (part := [ret,spacedThis,semi]) (ts := [rb]) (r := ⟨[(.Return,true)],_,.always⟩)
    (by iterate 8 apply List.Mem.tail
        exact .head _) ?_ ?_ rfl .done
  · intro p b mem
    simp at mem
    obtain ⟨rfl,rfl⟩ := mem
    rfl
  refine Derivation.call (part := [ret,spacedThis,semi]) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word rfl (.noLT rfl ?_)) rfl .done
  refine Derivation.call (part := [spacedThis]) (ts := [semi,rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  iterate 20 prefixRule [spacedThis] leaving [semi,rb]
  exact .word (t := spacedThis) rfl .done

theorem returns_this (r : Realm) (opts : Options) :
    Typed (context r opts) (root (returned r)) := by
  have p := Checks.AtomSupport.input_of_parse (ctx := context r opts) (returned r) []
    (Checks.AtomSupport.valid rfl rfl)
  rw [ModuleCoverage.Expressions.unmasked] at p
  exact Functions.Returns.typed_empty_params p (by decide) rfl rfl rfl

end Checks.ModuleFunctionExpr
