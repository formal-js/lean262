import Ecma262.Runtime.Tail.Resources.BranchHistory
import Checks.CallAudit

namespace Checks.TailBranch
open Ecma262 Grammar Runtime Runtime.Tail.Resources
open Checks.ClassSyntax (MatchNT)
open Checks.ASI.SourceCheck (letter)
open Checks.CallAudit (rhsExpr)
set_option maxRecDepth 16384
set_option maxHeartbeats 1250000

def x : Token := {text := [120]}
def F : Token := {text := [70]}
def question : Token := {text := [63]}
def colon : Token := {text := [58]}
def lp : Token := {text := [40]}
def rp : Token := {text := [41]}
def minus : Token := {text := [45]}
def big : Token := {text := [49,110]}
def arrow : Token := {text := [61,62]}

def argument := [x,minus,big]
def args := lp :: argument ++ [rp]
def callTokens := F :: args
def conditionalTokens := x :: question :: callTokens ++ [colon,x]
def source := x :: arrow :: conditionalTokens

def binding : MatchNT .BindingIdentifier [x] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [x]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := [x]) (ts := rest) (r := ⟨[],_,.exclude ReservedWord⟩)
    (.head _) (by simp) (.token (t := x) ?_ .done) rfl .done
  exact letter 120 rfl .done

def select (which : Bool) : MatchNT .MemberExpression [if which then F else x] := by
  let t := if which then F else x
  intro ρ args rest out body next
  refine Derivation.call (part := [t]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := [t]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  prefixRule [t] leaving rest
  refine Derivation.call (part := [t]) (ts := rest) (r := ⟨[],_,.exclude ReservedWord⟩)
    (.head _) (by simp) (.token (t := t) ?_ .done) (by cases which <;> rfl) .done
  cases which
  · exact letter 120 rfl .done
  exact letter 70 rfl .done

def one : MatchNT .PrimaryExpression [big] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [big]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl next
  refine Derivation.call (part := [big]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) (.token (t := big) ?_ .done) rfl .done
  refine Derivation.call (part := input [49,110]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := input [49,110]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := input [49]) (ts := input [110]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.chars (ps := [49]) (ts := input [110]) rfl .done) rfl (.skip ?_)
  firstRule (input [110])
  exact .chars (ps := [110]) (ts := []) rfl .done

def subtraction : MatchNT .AssignmentExpression argument := by
  intro ρ args rest out body next
  refine Derivation.call (part := argument) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  iterate 10 prefixRule argument leaving rest
  refine Derivation.call (part := argument) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  refine Derivation.call (part := [x]) (ts := minus :: big :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := minus) rfl ?_)
  · iterate 6 prefixRule [x] leaving (minus :: big :: rest)
    exact select false (rest := minus :: big :: rest) .done
  iterate 7 prefixRule [big] leaving rest
  exact one (rest := rest) .done

def arguments : MatchNT .Arguments args := by
  intro ρ pars rest out body next
  refine Derivation.call (part := args) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word (t := lp) rfl ?_) rfl next
  exact Derivation.call (part := argument) (ts := rp :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (subtraction (rest := rp :: rest) .done) rfl (.skip (.word rfl .done))

def lhs : MatchNT .LeftHandSideExpression callTokens := by
  intro ρ pars rest out body next
  refine Derivation.call (part := callTokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl next
  iterate 2 prefixRule callTokens leaving rest
  exact select true (rest := args ++ rest) (arguments (rest := rest) .done)

def callMember (env : Env) : Parse {} .CallMemberExpression (arrowArgs env) callTokens := by
  prefixRule callTokens leaving []
  exact select true (rest := args) (arguments (rest := []) .done)

def test : MatchNT .ShortCircuitExpression [x] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [x]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  iterate 15 prefixRule [x] leaving rest
  exact select false (rest := rest) .done

def fallback : MatchNT .AssignmentExpression [x] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [x]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  prefixRule [x] leaving rest
  exact test (rest := rest) .done

def asArrow : MatchNT .ArrowFunction source := by
  intro ρ pars rest out body next
  refine Derivation.call (part := source) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := [x]) (ts := arrow :: conditionalTokens ++ rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (binding (rest := arrow :: conditionalTokens ++ rest) .done) rfl
      (.noLT rfl (.word (t := arrow) rfl ?_))
  refine Derivation.call (part := conditionalTokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.look rfl ?_) rfl .done
  iterate 2 prefixRule conditionalTokens leaving rest
  refine Derivation.call (part := conditionalTokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  exact test (rest := question :: callTokens ++ colon :: x :: rest) (.word rfl
    (rhsExpr lhs (rest := colon :: x :: rest) (.word rfl (fallback (rest := rest) .done))))

def parsed : Parse {} .ArrowFunction [.on .In] source :=
  asArrow (rest := []) .done

def refined : { n : Node // Refines {} (root parsed) n } := by
  refine' ⟨?_,?_⟩
  rotate_left
  refine' .production (.cons .unchanged (.cons .unchanged (.cons ?_ .nil)))
  rotate_left
  iterate 3 refine' .production (.cons ?_ .nil); rotate_left
  refine' .production (.cons .unchanged (.cons .unchanged
    (.cons ?_ (.cons .unchanged (.cons .unchanged .nil)))))
  rotate_left
  iterate 17 refine' .production (.cons ?_ .nil); rotate_left
  exact .callMember _ rfl (callMember _) .unchanged

def spec : OrdinaryFunctionSyntax :=
  let n := refined.val
  ⟨sourceText source,n.children[0]?.getD n,n.children[2]?.getD n,true,false,[],{}⟩

theorem text : spec.source = [120,61,62,120,63,70,40,120,45,49,110,41,58,120] := rfl

theorem translated (r : Realm) :
    ScriptSyntax.translateBody r {strict := true} {} refined.val =
      .ok (.expr (ScriptSyntax.arrowExpression spec)) := by
  have check (b : Bool) : let a := {r with browser := b}
      ScriptSyntax.translateBody a {strict := true} {} refined.val =
        .ok (.expr (ScriptSyntax.arrowExpression spec)) := by
    cases b <;> rfl
  exact check r.browser

theorem compiled (r : Realm) (h : Heap) (ctx : ExecutionContext) (id : EnvId) :
    Branch.Compiled {} r (ArrowAudit.closure h ctx id spec) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  have check (b : Bool) : let a := {r with browser := b}
      compileFunction a (ArrowAudit.closure h ctx id spec) {} =
        .ok (Branch.code (Branch.body a)) := by
    cases b <;> rfl
  exact check r.browser

end Checks.TailBranch
