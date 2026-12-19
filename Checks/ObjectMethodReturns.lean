import Ecma262.Runtime.ExpressionCoverage.ObjectMethods.Returns
import Ecma262.Runtime.ExpressionCoverage.Core
import Checks.ObjectMethodSupport
import Checks.ArrowReturns

namespace Checks.ObjectMethodReturns
open Ecma262 Ecma262.Runtime Ecma262.Grammar
open ExpressionCoverage (Input)
open ExpressionCoverage.ObjectMethods.Returns (plain)
open Checks.MethodDefinitionAudit (getT setT asyncT star ident publicKey params)
open Checks.ClassSyntax (MatchNT lp rp left right semi)
open Checks.ArrowReturns (body bare value)
open Checks.SwitchAudit (spaced)
open Checks.SimpleAudit (ret)
open Checks.ParameterErrors (x paramX)
open Checks.AtomSupport (context input_of_parse valid)

set_option maxRecDepth 16384
set_option maxHeartbeats 2800000

def callSpan := [ident,lp,rp,left,ret,spaced,semi,right]

def ordinary : Parse {} .MethodDefinition [] callSpan := by
  firstRule callSpan
  exact publicKey (rest := [lp,rp,left,ret,spaced,semi,right]) (.word rfl
    (params (.word rfl (.word rfl (body value (rest := [right]) (.word rfl .done))))))

def getter : Parse {} .MethodDefinition [] (getT :: callSpan) := by
  refine Derivation.call (part := getT :: callSpan) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) (.word rfl ?_) rfl .done
  exact publicKey (rest := [lp,rp,left,ret,spaced,semi,right]) (.word rfl
    (.word rfl (.word rfl (body value (rest := [right]) (.word rfl .done)))))

def setter : Parse {} .MethodDefinition [] [setT,ident,lp,x,rp,left,ret,semi,right] := by
  refine Derivation.call (part := [setT,ident,lp,x,rp,left,ret,semi,right]) (ts := [])
    (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (by simp) (.word rfl ?_) rfl .done
  refine publicKey (rest := [lp,x,rp,left,ret,semi,right]) (.word rfl ?_)
  exact Derivation.call (part := [x]) (ts := [rp,left,ret,semi,right]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (paramX .done) rfl
    (.word rfl (.word rfl (body bare (rest := [right]) (.word rfl .done))))

def generator : Parse {} .MethodDefinition [] (star :: callSpan) := by
  refine Derivation.call (part := star :: callSpan) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  prefixRule (star :: callSpan) leaving []
  refine .word rfl (publicKey (rest := [lp,rp,left,ret,spaced,semi,right])
    (.word rfl (params (.word rfl (.word rfl ?_)))))
  exact Derivation.call (part := [ret,spaced,semi]) (ts := [right]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (body value (rest := [right]) .done) rfl (.word rfl .done)

def asynchronous : Parse {} .MethodDefinition [] (asyncT :: callSpan) := by
  refine Derivation.call (part := asyncT :: callSpan) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  prefixRule (asyncT :: callSpan) leaving []
  refine .word rfl (.noLT rfl (publicKey (rest := [lp,rp,left,ret,spaced,semi,right])
    (.word rfl (params (.word rfl (.word rfl ?_))))))
  exact Derivation.call (part := [ret,spaced,semi]) (ts := [right]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (body value (rest := [right]) .done) rfl (.word rfl .done)

def asyncGen : Parse {} .MethodDefinition [] (asyncT :: star :: callSpan) := by
  refine Derivation.call (part := asyncT :: star :: callSpan) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
  prefixRule (asyncT :: star :: callSpan) leaving []
  refine .word rfl (.noLT rfl (.word rfl (publicKey (rest := [lp,rp,left,ret,spaced,semi,right])
    (.word rfl (params (.word rfl (.word rfl ?_)))))))
  exact Derivation.call (part := [ret,spaced,semi]) (ts := [right]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (body value (rest := [right]) .done) rfl (.word rfl .done)

def examples := [root ordinary,root getter,root setter,root asynchronous,root generator,root asyncGen]

theorem all_six :
    examples.all plain = true ∧ examples.any ExpressionCoverage.ObjectMethods.plain = false := by
  constructor <;> rfl

open ExpressionCoverage in
/-- Reconstruct all method-body obligations from the standalone method's
own static checks. This exercises the same general theorem as the
accepted-script proof with the body expression proved separately. -/
theorem standalone {ctx : Context} {node : Node}
    (src : Input ctx .MethodDefinition node) (yes : plain node = true)
    (check : SourceCode.checkFunction ctx.cfg (Grammar.Classes.definition node) = .ok ())
    (safe : (Grammar.Classes.definition node).children.reverse[1]?.any core = true)
    (args : ∀ path, ParameterAudit.inputs ctx.realm ctx.opts ctx.cfg (0::path)
      ((Grammar.Classes.definition node).children.reverse[4]?.getD node)) :
    Objects.Method ctx node := by
  intro k defn p d ops path
  rw [d.properties.1] at check safe args
  have test := ((ObjectMethods.Returns.fields d).mp yes).2.2
  apply ObjectMethods.Returns.body src d test _ check
  · have same : p.inner ctx.cfg k = ctx.cfg := by
      simp [MethodDefinitionAudit.Parts.inner,FunctionBody.noDirective test]
    rw [same]
    cases d.layout <;> exact args path
  · have allowed : core (p.code k) = true := by cases d.layout <;> exact safe
    exact fun _ below => core_typed allowed below.position (by decide) (by decide)

def mask := [false,false,false,false,false,false,false,true,false]

theorem setter_body (r : Realm) (strict : Bool) :
    ExpressionCoverage.Objects.Method (context r strict) (ASI.restoreSpans mask (root setter)) := by
  have origin := input_of_parse (ctx := context r strict) setter mask (valid rfl (by cases strict <;> rfl))
  refine standalone origin rfl (by cases strict <;> rfl) rfl ?_
  intro path
  cases strict <;> exact ⟨⟨⟨⟨⟨lit "x",rfl,rfl⟩,trivial⟩,trivial⟩,trivial⟩,trivial⟩

theorem async_generator_body (r : Realm) :
    ExpressionCoverage.Objects.Method (context r true) (ASI.restoreSpans [] (root asyncGen)) := by
  have origin := input_of_parse (ctx := context r true) asyncGen [] (valid rfl rfl)
  exact standalone origin rfl rfl rfl (fun _ => ⟨trivial,trivial⟩)

theorem legal :
    examples.all (fun n => (SourceCode.checkFunction {} (Grammar.Classes.definition n)).isOk) =
      true := by rfl

end Checks.ObjectMethodReturns
