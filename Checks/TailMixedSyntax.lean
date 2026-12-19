import Ecma262.Runtime.StrictMode.Traversal
import Checks.TailLexical
import Ecma262.Runtime.Tail.Resources.MixedBody

namespace Checks.TailMixed
open Ecma262 Grammar Runtime Runtime.Tail.Resources
open Checks.Arrow (lp rp arrow params supplemental)
open Checks.CallAudit (emptyArgs rhsExpr)
open Checks.PatternAudit (thisT thisRhs)
open Checks.ClassSyntax (MatchNT)
set_option maxRecDepth 16384
set_option maxHeartbeats 950000

/-- function(){return (()=>this)();}, in a strict surrounding context. -/
def keyword : Token := {text := [102,117,110,99,116,105,111,110]}
def lb : Token := {text := [123]}
def rb : Token := {text := [125]}
def ret : Token := {text := [114,101,116,117,114,110]}
def semi : Token := {text := [59]}
def inner := [lp,rp,arrow,thisT]
def wrapped := lp :: inner ++ [rp]
def invokeTokens := wrapped ++ [lp,rp]
def statements := ret :: invokeTokens ++ [semi]
def source := [keyword,lp,rp,lb] ++ statements ++ [rb]

def expression : MatchNT .Expression inner := by
  intro ρ args rest out body next
  refine Derivation.call (part := inner) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := inner) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  prefixRule inner leaving rest
  refine Derivation.call (part := params) (ts := arrow :: thisT :: rest)
    (r := ⟨[],[.call .CoverParenthesizedExpressionAndArrowParameterList [.pass .Yield,.pass .Await]],.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl (.noLT rfl (.word (t := arrow) rfl ?_))
  · prefixRule params leaving (arrow :: thisT :: rest)
    exact .word (t := lp) rfl (.word (t := rp) rfl .done)
  · refine Derivation.call (part := [thisT]) (ts := rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.look rfl ?_) rfl .done
    prefixRule [thisT] leaving rest
    exact thisRhs (rest := rest) .done

def grouped (env : Env) : Parse {} .ParenthesizedExpression (arrowArgs env) wrapped := by
  prefixRule wrapped leaving []
  exact .word (t := lp) rfl (expression (rest := [rp]) (.word rfl .done))

def member : MatchNT .MemberExpression wrapped := by
  intro ρ args rest out body next
  refine Derivation.call (part := wrapped) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := wrapped) (ts := rest)
    (r := ⟨[],[.call .CoverParenthesizedExpressionAndArrowParameterList [.pass .Yield,.pass .Await]],.always⟩)
    ?_ (by simp) ?_ rfl .done
  · iterate 12 apply List.Mem.tail
    exact .head _
  refine Derivation.call (part := wrapped) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  exact .word (t := lp) rfl (expression (rest := rp :: rest) (.skip (.word rfl .done)))

def callMember (env : Env) : Parse {} .CallMemberExpression (arrowArgs env) invokeTokens := by
  prefixRule invokeTokens leaving []
  exact member (rest := [lp,rp]) (emptyArgs (rest := []) .done)

def lhs : MatchNT .LeftHandSideExpression invokeTokens := by
  intro ρ args rest out body next
  refine Derivation.call (part := invokeTokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl next
  iterate 2 prefixRule invokeTokens leaving rest
  exact member (rest := lp :: rp :: rest) (emptyArgs (rest := rest) .done)

def parsed : Parse {} .FunctionExpression [] source := by
  prefixRule source leaving []
  refine .word (t := keyword) rfl (.skip (.word (t := lp) rfl ?_))
  refine Derivation.call (part := []) (ts := rp :: lb :: statements ++ [rb])
    (r := ⟨[],_,.always⟩) (.head _) (by simp) .done rfl
      (.word (t := rp) rfl (.word (t := lb) rfl ?_))
  refine Derivation.call (part := statements) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := rb) rfl .done)
  prefixRule statements leaving [rb]
  refine .take ?_
  iterate 2 prefixRule statements leaving [rb]
  refine Derivation.call (part := statements) (ts := [rb])
    (r := ⟨[(.Return,true)],[.call .ReturnStatement [.pass .Yield,.pass .Await]],.always⟩)
    ?_ ?_ ?_ rfl .done
  · iterate 8 apply List.Mem.tail
    exact .head _
  · intro p b h
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  refine Derivation.call (part := statements) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word (t := ret) rfl (.noLT rfl ?_)) rfl .done
  exact Derivation.call (part := invokeTokens) (ts := [semi,rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (rhsExpr lhs (rest := [semi,rb]) .done) rfl (.word rfl .done)

def refined : { n : Node // Refines {} (root parsed) n } := by
  refine' ⟨?_,?_⟩
  rotate_left
  refine' .production (.cons .unchanged (.cons .unchanged (.cons .unchanged
    (.cons .unchanged (.cons .unchanged (.cons ?_ (.cons .unchanged .nil)))))))
  rotate_left
  iterate 5 refine' .production (.cons ?_ .nil); rotate_left
  refine' .production (.cons .unchanged (.cons ?_ (.cons .unchanged .nil)))
  rotate_left
  iterate 18 refine' .production (.cons ?_ .nil); rotate_left
  refine' .callMember _ rfl (callMember _) ?_
  rotate_left
  refine' .production (.cons (.production (.cons ?_ .nil)) (.cons .unchanged .nil))
  rotate_left
  refine' .grouping _ rfl (grouped _) ?_
  rotate_left
  refine' .production (.cons .unchanged (.cons ?_ (.cons .unchanged .nil)))
  rotate_left
  iterate 2 refine' .production (.cons ?_ .nil); rotate_left
  refine' .production (.cons ?_ (.cons .unchanged (.cons .unchanged .nil)))
  rotate_left
  exact .arrow _ rfl (supplemental _) .unchanged

def outer : OrdinaryFunctionSyntax :=
  let t := refined.val
  ⟨sourceText source,t.children[2]?.getD t,t.children[5]?.getD t,true,false,[],{}⟩

def nested (r : Realm) : OrdinaryFunctionSyntax :=
  let path := [0,0,1] ++ List.replicate 22 0 ++ [1,0,0,0,0,0]
  let t := (Runtime.AnnexC.occurrence outer.body path.reverse).getD outer.body
  ⟨sourceText t.span,t.children[0]?.getD t,t.children[2]?.getD t,true,false,
    path ++ [1],{annexB := r.browser}⟩

theorem strict_translation (r : Realm) :
    ScriptSyntax.translateBody r {strict := true} {} refined.val =
    .ok (.expr (ScriptSyntax.functionExpression outer none)) := by
  have check (b : Bool) : let a := {r with browser := b}
      ScriptSyntax.translateBody a {strict := true} {} refined.val =
        .ok (.expr (ScriptSyntax.functionExpression outer none)) := by
    cases b <;> rfl
  exact check r.browser

theorem returns (r : Realm) : Mixed.ReturnsThis {} (nested r) :=
  ⟨fun _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,fun _ _ _ => rfl⟩

def slot (h : Heap) (ctx : ExecutionContext) (env : EnvId) :=
  FunctionDefinitionAudit.slots h ctx outer false env ctx.privateEnv

theorem ordinary (h : Heap) (ctx : ExecutionContext) (env : EnvId) : Mixed.Strict (slot h ctx env) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem compiled (r : Realm) (h : Heap) (ctx : ExecutionContext) (env : EnvId) :
    compileFunction r (slot h ctx env) {} = .ok ⟨[],Mixed.body r (nested r)⟩ := by
  have check (b : Bool) : let a := {r with browser := b}
      compileFunction a (slot h ctx env) {} = .ok ⟨[],Mixed.body a (nested a)⟩ := by
    cases b <;> rfl
  exact check r.browser

end Checks.TailMixed
