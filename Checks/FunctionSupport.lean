import Ecma262.Runtime.ExpressionCoverage.Functions.Plain
import Ecma262.Runtime.ExpressionCoverage.Functions.Oversized
import Checks.AtomSupport
import Checks.FunctionDefinitionAudit
import Checks.AsyncSyntax
import Checks.Generators

namespace Checks.FunctionSupport
open Ecma262 Ecma262.Runtime Ecma262.Grammar Runtime.ExpressionCoverage
open Runtime.ExpressionCoverage.Functions
open Checks.AtomSupport (input_of_parse valid)
open Checks.Generators (fn star lp rp lb rb defaultTokens asyncTok)
open Checks.ClassSyntax (binding bindingC)

set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

def namedTokens := [asyncTok,fn,binding,lp,rp,lb,rb]
def named : Parse {} .AsyncFunctionExpression [] namedTokens := by
  firstRule namedTokens
  refine .word (t := asyncTok) rfl (.noLT rfl (.word (t := fn) rfl (.take ?_)))
  refine bindingC (rest := [lp,rp,lb,rb]) (.word (t := lp) rfl ?_)
  refine Derivation.call (part := []) (ts := [rp,lb,rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl (.word (t := rp) rfl (.word (t := lb) rfl ?_))
  refine Derivation.call (part := []) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := rb) rfl .done)
  iterate 2 prefixRule [] leaving [rb]
  exact .skip .done

def asyncGenerator : Parse {} .AsyncGeneratorExpression [] defaultTokens := by
  firstRule defaultTokens
  refine .word (t := asyncTok) rfl (.noLT rfl (.word (t := fn) rfl
    (.word (t := star) rfl (.skip (.word (t := lp) rfl ?_)))))
  refine Derivation.call (part := []) (ts := [rp,lb,rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl (.word (t := rp) rfl (.word (t := lb) rfl ?_))
  refine Derivation.call (part := []) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := rb) rfl .done)
  iterate 2 prefixRule [] leaving [rb]
  exact .skip .done

def context (r : Realm) : Context := ⟨r,{},{},{strict := true}⟩

theorem allKinds (r : Realm) :
    Typed (context r) (root Checks.FunctionDefinitionAudit.anonymous) ∧
    Typed (context r) (root named) ∧ Typed (context r) (root Checks.Generators.anonymous) ∧
    Typed (context r) (root asyncGenerator) := by
  refine ⟨?_,?_,?_,?_⟩
  · have p : Input (context r) .FunctionExpression (root Checks.FunctionDefinitionAudit.anonymous) :=
      input_of_parse (ctx := context r) Checks.FunctionDefinitionAudit.anonymous [] (valid rfl rfl)
    exact typed p (by decide) (ready_empty rfl ⟨_,_,rfl⟩ rfl)
  · have p : Input (context r) .AsyncFunctionExpression (root named) :=
      input_of_parse (ctx := context r) named [] (valid rfl rfl)
    exact typed p (by decide) (ready_empty rfl ⟨_,_,rfl⟩ rfl)
  · have p : Input (context r) .GeneratorExpression (root Checks.Generators.anonymous) :=
      input_of_parse (ctx := context r) Checks.Generators.anonymous [] (valid rfl rfl)
    exact typed p (by decide) (ready_empty rfl ⟨_,_,rfl⟩ rfl)
  · have p : Input (context r) .AsyncGeneratorExpression (root asyncGenerator) :=
      input_of_parse (ctx := context r) asyncGenerator [] (valid rfl rfl)
    exact typed p (by decide) (ready_empty rfl ⟨_,_,rfl⟩ rfl)

/-- Exactly one code unit past the largest representable String. -/
theorem exceeded (cfg : Config) (web : Bool) :
    validExpressions cfg web (root (Oversized.parse (2^53-1) (by decide))) = .error .stringLimit :=
  Oversized.checked _ (by decide) cfg web


open Checks.ParameterErrors (x comma dots firstX)

def restTokens := [fn,lp,x,comma,dots,binding,rp,lb,rb]
def withRest : Parse {} .FunctionExpression [] restTokens := by
  firstRule restTokens
  refine .word (t := fn) rfl (.skip (.word (t := lp) rfl ?_))
  refine Derivation.call (part := [x,comma,dots,binding]) (ts := [rp,lb,rb]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp)
    (firstX (rest := [comma,dots,binding,rp,lb,rb]) (.word (t := comma) rfl ?_)) rfl
    (.word (t := rp) rfl (.word (t := lb) rfl ?_))
  · iterate 2
      refine Derivation.call (part := [dots,binding]) (ts := [rp,lb,rb]) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) ?_ rfl .done
    exact .word (t := dots) rfl (bindingC .done)
  · refine Derivation.call (part := []) (ts := [rb]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl (.word (t := rb) rfl .done)
    prefixRule [] leaving [rb]
    exact .skip .done

theorem syntaxTest :
    plain (root withRest) = true ∧
    plain (root named) = true ∧
    plain (root Checks.Generators.anonymous) = true ∧
    plain (root asyncGenerator) = true ∧
    plain (root Checks.FunctionDefinitionAudit.asynchronous) = false ∧
    plain (root Checks.AsyncSyntax.actual) = false := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem restFields (r : Realm) : Plain (root withRest) := by
  have p : Input (context r) .FunctionExpression (root withRest) :=
    input_of_parse (ctx := context r) withRest [] (valid rfl rfl)
  exact (plain_iff p (by decide)).mp syntaxTest.1

end Checks.FunctionSupport
