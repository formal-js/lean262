import Checks.Contains
import Checks.TranslationAudit
import Ecma262.Grammar.FunctionEarlyAudit

namespace Checks.FunctionEarlyAudit
open Ecma262 Ecma262.Grammar SourceCode
open Checks.ParameterErrors (left right x bindingX)
open Checks.TranslationAudit (asyncName arrow semi)
open Checks.Refinement (asyncToken lp rp)

set_option maxRecDepth 16384
set_option maxHeartbeats 2700000

def y : Token := {text := [121,105,101,108,100]}
def star : Token := {text := [42]}
def fn : Token := {text := [102,117,110,99,116,105,111,110]}
def headSpan := [asyncToken,lp,y,rp]
def arrowSpan := headSpan ++ [arrow,left,right]
def stmt := arrowSpan ++ [semi]
def source := [fn,star,x,lp,rp,left] ++ stmt ++ [right]

/-- Raw Script derivation of function*x(){async(yield)=>{};}. The
generator's [+Yield] induces an actual YieldExpression argument. -/
def parsed : Parse {} .Script [] source := by
  firstRule source
  refine .take ?_
  iterate 2 firstRule source
  refine Derivation.call (part := source) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  firstRule source
  refine Derivation.call (part := source) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  firstRule source
  refine .word (t := fn) rfl (.word (t := star) rfl ?_)
  refine bindingX (rest := lp::rp::left::(stmt ++ [right])) (.word (t := lp) rfl ?_)
  refine Derivation.call (part := []) (ts := rp::left::(stmt ++ [right])) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl (.word (t := rp) rfl (.word (t := left) rfl ?_))
  refine Derivation.call (part := stmt) (ts := [right]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := right) rfl .done)
  iterate 2 prefixRule stmt leaving [right]
  refine .take ?_
  iterate 2 prefixRule stmt leaving [right]
  refine Derivation.call (part := stmt) (ts := [right]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
  prefixRule stmt leaving [right]
  refine .look rfl ?_
  refine Derivation.call (part := arrowSpan) (ts := [semi,right]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := semi) rfl .done)
  refine Derivation.call (part := arrowSpan) (ts := [semi,right]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
  refine Derivation.call (part := arrowSpan) (ts := [semi,right]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  let rest := [arrow,left,right,semi,right]
  refine Derivation.call (part := headSpan) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.noLT rfl (.word (t := arrow) rfl ?_))
  · refine Derivation.call (part := [asyncToken]) (ts := lp::y::rp::rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl ?_
    · refine Derivation.call (part := [asyncToken]) (ts := lp::y::rp::rest) (r := ⟨[],_,.always⟩)
        (.tail _ (.head _)) (by simp) ?_ rfl .done
      prefixRule [asyncToken] leaving (lp::y::rp::rest)
      exact .call (part := [asyncToken]) (ts := lp::y::rp::rest)
        (r := ⟨[],_,.exclude ReservedWord⟩) (.head _) (by simp)
        (.token (t := asyncToken) (asyncName .done) .done) rfl .done
    · refine Derivation.call (part := [lp,y,rp]) (ts := rest) (r := ⟨[],_,.always⟩)
        (.tail _ (.head _)) (by simp) (.word (t := lp) rfl ?_) rfl .done
      refine Derivation.call (part := [y]) (ts := rp::rest) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) ?_ rfl (.skip (.word (t := rp) rfl .done))
      refine Derivation.call (part := [y]) (ts := rp::rest) (r := ⟨[(.Yield,true)],_,.always⟩)
        (.tail _ (.head _)) (by intro p b e; simp only [List.mem_singleton,Prod.mk.injEq] at e; obtain ⟨rfl,rfl⟩ := e; rfl) ?_ rfl .done
      prefixRule [y] leaving (rp::rest)
      exact .word (t := y) rfl .done
  · refine Derivation.call (part := [left,right]) (ts := [semi,right]) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) (.word (t := left) rfl ?_) rfl .done
    refine Derivation.call (part := []) (ts := [right,semi,right]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl (.word (t := right) rfl .done)
    iterate 2 prefixRule [] leaving [right,semi,right]
    exact .skip .done

def headParse : Parse {} .AsyncArrowHead [] headSpan := by
  firstRule headSpan
  refine .word (t := asyncToken) rfl (.noLT rfl ?_)
  firstRule [lp,y,rp]
  refine .word (t := lp) rfl ?_
  refine Derivation.call (part := [y]) (ts := [rp]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := rp) rfl .done)
  refine Derivation.call (part := [y]) (ts := [rp]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  iterate 4 prefixRule [y] leaving [rp]
  exact .call (part := [y]) (ts := [rp]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word (t := y) rfl .done) rfl (.skip .done)

def resolved : Node := (root parsed).fold fun n cs =>
  match n with
  | .production .CoverCallExpressionAndAsyncArrowHead .. => root headParse
  | .production nt ts env _ => .production nt ts env cs
  | _ => n

theorem text : ASI.Text {} .Script [] (rawTokens source) (root parsed) := by
  have ok : FunctionEarlyAudit.Scanner.check true source = true := by decide +kernel
  obtain ⟨_,lex⟩ := FunctionEarlyAudit.Scanner.scan (before := []) ok rfl
  refine .parsed lex parsed ?_ .unchanged
  iterate 15 refine .copy (fun h => Bool.false_ne_true h.1) ?_
  exact .finish

def rawHead := (root parsed).fold fun n cs =>
  if n.symbol == some .CoverCallExpressionAndAsyncArrowHead then some n
  else cs.findSome? id

theorem exhausted : Supplemental.Exhausted {} (root parsed) := by
  apply Grammar.FunctionEarlyAudit.Blocked.exhausted
  iterate 6 refine .via (i := 0) rfl rfl ?_
  refine .via (i := 7) rfl rfl ?_
  iterate 9 refine .via (i := 0) rfl rfl ?_
  exact .here rfl rfl

theorem contrast :
    rawHead.any (fun n => containsNonterminal n .YieldExpression) = true ∧
    rawHead.any validAsyncCover = false ∧
    containsNonterminal (root headParse) .YieldExpression = false ∧
    check .script {} resolved = .ok () := ⟨rfl,rfl,rfl,rfl⟩

namespace Await
open Checks.Refinement (awaitToken thisToken)
def eqTok : Token := {text := [61]}
def plus : Token := {text := [43]}
def sum := [awaitToken,plus,thisToken]
def param := x::eqTok::sum
def headTokens := [asyncToken,lp] ++ param ++ [rp]
def function := headTokens ++ [arrow,left,right]
def tokens := function ++ [semi]

/-- The initial parse matches await as an IdentifierReference, with
binary addition. The arrow is in Script code and not nested. -/
def script : Parse {} .Script [] tokens := by
  firstRule tokens
  refine .take ?_
  iterate 3 firstRule tokens
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
  firstRule tokens
  refine .look rfl ?_
  refine Derivation.call (part := function) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := semi) rfl .done)
  refine Derivation.call (part := function) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
  refine Derivation.call (part := function) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  let rest := [arrow,left,right,semi]
  refine Derivation.call (part := headTokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.noLT rfl (.word (t := arrow) rfl ?_))
  · let tail := lp :: (param ++ rp::rest)
    refine Derivation.call (part := [asyncToken]) (ts := tail) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl ?_
    · refine Derivation.call (part := [asyncToken]) (ts := tail) (r := ⟨[],_,.always⟩)
        (.tail _ (.head _)) (by simp) ?_ rfl .done
      prefixRule [asyncToken] leaving tail
      exact .call (part := [asyncToken]) (ts := tail)
        (r := ⟨[],_,.exclude ReservedWord⟩) (.head _) (by simp)
        (.token (t := asyncToken) (asyncName .done) .done) rfl .done
    · refine Derivation.call (part := lp :: (param ++ [rp])) (ts := rest)
        (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) (.word (t := lp) rfl ?_) rfl .done
      refine Derivation.call (part := param) (ts := rp::rest) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) ?_ rfl (.skip (.word (t := rp) rfl .done))
      refine Derivation.call (part := param) (ts := rp::rest) (r := ⟨[],_,.always⟩)
        (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) ?_ rfl .done
      let endX := eqTok :: (sum ++ rp::rest)
      refine Derivation.call (part := [x]) (ts := endX) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) ?_ rfl (.word (t := eqTok) rfl ?_)
      · iterate 2 prefixRule [x] leaving endX
        refine Derivation.call (part := [x]) (ts := endX) (r := ⟨[],_,.always⟩)
          (.tail _ (.head _)) (by simp) ?_ rfl .done
        prefixRule [x] leaving endX
        exact .call (part := [x]) (ts := endX) (r := ⟨[],_,.exclude ReservedWord⟩)
          (.head _) (by simp) (.token (t := x) (Checks.ASI.SourceCheck.letter 120 rfl .done) .done)
          rfl .done
      · iterate 11 prefixRule sum leaving (rp::rest)
        refine Derivation.call (part := sum) (ts := rp::rest) (r := ⟨[],_,.always⟩)
          (.tail _ (.head _)) (by simp) ?_ rfl .done
        let tailA := plus :: thisToken :: rp :: rest
        refine Derivation.call (part := [awaitToken]) (ts := tailA) (r := ⟨[],_,.always⟩)
          (.head _) (by simp) ?_ rfl (.word (t := plus) rfl ?_)
        · iterate 7 prefixRule [awaitToken] leaving tailA
          refine Derivation.call (part := [awaitToken]) (ts := tailA) (r := ⟨[],_,.always⟩)
            (.tail _ (.head _)) (by simp) ?_ rfl .done
          exact .call (part := [awaitToken]) (ts := tailA) (r := ⟨[(.Await,false)],_,.always⟩)
            (.tail _ (.tail _ (.head _))) (by
              intro p b e; simp only [List.mem_singleton,Prod.mk.injEq] at e
              obtain ⟨rfl,rfl⟩ := e; rfl) (.word (t := awaitToken) rfl .done) rfl .done
        · iterate 8 prefixRule [thisToken] leaving (rp::rest)
          exact .word (t := thisToken) rfl .done
  · refine Derivation.call (part := [left,right]) (ts := [semi]) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) (.word (t := left) rfl ?_) rfl .done
    refine Derivation.call (part := []) (ts := [right,semi]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl (.word (t := right) rfl .done)
    iterate 2 prefixRule [] leaving [right,semi]
    exact .skip .done

theorem text : ASI.Text {} .Script [] (rawTokens tokens) (root script) := by
  have ok : FunctionEarlyAudit.Scanner.check true tokens = true := by decide +kernel
  obtain ⟨_,lex⟩ := FunctionEarlyAudit.Scanner.scan (before := []) ok rfl
  refine .parsed lex script ?_ .unchanged
  iterate 12 refine .copy (fun h => Bool.false_ne_true h.1) ?_
  exact .finish

/-- The exact same span is a single defaulted BindingIdentifier when
reparsed. The [+Await] flag now introduces an await over unary plus. -/
def head : Parse {} .AsyncArrowHead [] headTokens := by
  firstRule headTokens
  refine .word (t := asyncToken) rfl (.noLT rfl ?_)
  firstRule (lp :: (param ++ [rp]))
  refine .word (t := lp) rfl ?_
  refine Derivation.call (part := param) (ts := [rp]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := rp) rfl .done)
  refine Derivation.call (part := param) (ts := [rp]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  iterate 4 prefixRule param leaving [rp]
  refine bindingX (rest := eqTok::(sum ++ [rp])) (.take ?_)
  prefixRule (eqTok::sum) leaving [rp]
  refine .word (t := eqTok) rfl ?_
  iterate 14 prefixRule sum leaving [rp]
  refine Derivation.call (part := sum) (ts := [rp])
    (r := ⟨[(.Await,true)],_,.always⟩)
    (List.getElem_mem (l := rulesUnaryExpression) (n := 8) (by decide)) (by
      intro p b e; simp only [List.mem_singleton,Prod.mk.injEq] at e
      obtain ⟨rfl,rfl⟩ := e; rfl) ?_ rfl .done
  prefixRule sum leaving [rp]
  refine .word (t := awaitToken) rfl ?_
  refine Derivation.call (part := [plus,thisToken]) (ts := [rp])
    (r := ⟨[],_,.always⟩)
    (List.getElem_mem (l := rulesUnaryExpression) (n := 4) (by decide)) (by simp)
    (.word (t := plus) rfl ?_) rfl .done
  iterate 6 prefixRule [thisToken] leaving [rp]
  exact .word (t := thisToken) rfl .done

def rawHead := (root script).fold fun n cs =>
  if n.symbol == some .CoverCallExpressionAndAsyncArrowHead then some n
  else cs.findSome? id

theorem contrast :
    rawHead.any (fun n => n.span == headTokens &&
      !containsNonterminal n .AwaitExpression && !containsNonterminal n .YieldExpression) = true ∧
    containsNonterminal (normalizeEquivalentCovers (root head)) .AwaitExpression = true ∧
    boundNames (root head) = .ok [Runtime.lit "x"] ∧
    checkTree {} {} (normalizeEquivalentCovers (root head)) = .ok () :=
  ⟨rfl,rfl,rfl,rfl⟩

def awaitParse : Parse {} .AwaitExpression [.off .Yield] sum := by
  firstRule sum
  refine .word (t := awaitToken) rfl ?_
  refine Derivation.call (part := [plus,thisToken]) (ts := [])
    (r := ⟨[],_,.always⟩)
    (List.getElem_mem (l := rulesUnaryExpression) (n := 4) (by decide)) (by simp)
    (.word (t := plus) rfl ?_) rfl .done
  iterate 6 firstRule [thisToken]
  exact .word (t := thisToken) rfl .done

def refinedHead : Node := (root head).fold fun n cs =>
  match n with
  | .production .CoverAwaitExpressionAndAwaitUsingDeclarationHead .. => root awaitParse
  | .production nt ts env _ => .production nt ts env cs
  | _ => n
theorem completeHead : FullyRefines {} (root head) refinedHead := by
  refine ⟨?_,rfl⟩
  refine .production (.cons .unchanged (.cons ?_ .nil))
  refine .production (.cons .unchanged (.cons ?_ (.cons .unchanged .nil)))
  iterate 5 refine .production (.cons ?_ .nil)
  refine .production (.cons .unchanged (.cons ?_ .nil))
  refine .production (.cons .unchanged (.cons ?_ .nil))
  iterate 14 refine .production (.cons ?_ .nil)
  exact .awaitExpression _ rfl awaitParse .unchanged

def resolved : Node := (root script).fold fun n cs =>
  match n with
  | .production .CoverCallExpressionAndAsyncArrowHead .. => refinedHead
  | .production nt ts env _ => .production nt ts env cs
  | _ => n

theorem resolution : FullyRefines {} (root script) resolved := by
  refine ⟨?_,rfl⟩
  iterate 5 refine .production (.cons ?_ .nil)
  refine .production (.cons ?_ (.cons .unchanged .nil))
  iterate 2 refine .production (.cons ?_ .nil)
  exact .asyncArrow _ rfl rfl head completeHead.refines .unchanged

theorem refined : ASI.RefinedText {} .Script [] (rawTokens tokens) resolved := by
  have ok : FunctionEarlyAudit.Scanner.check true tokens = true := by decide +kernel
  obtain ⟨_,lex⟩ := FunctionEarlyAudit.Scanner.scan (before := []) ok rfl
  refine .parsed lex script ?_ resolution
  iterate 12 refine .copy (fun h => Bool.false_ne_true h.1) ?_
  exact .finish

theorem accepted : Accepted .script {} (rawTokens tokens) resolved := by
  exact ⟨refined,rfl,Grammar.FunctionEarlyAudit.expressions rfl rfl⟩


/-- A defaulted parameter in the actual reparsed header is non-simple.
Inherited strictness allows the script's body here. Adding a local strict
directive would immediately reject the same header in either outer mode. -/
theorem strictness :
    simpleParameters refinedHead = false ∧
    checkTree {strict := true} {} resolved = .ok () ∧
    ∀ outer : Bool, checkParameters outer true refinedHead Checks.Contains.strictBody =
      .error .syntaxError := by
  exact ⟨rfl,rfl,fun outer => Grammar.FunctionEarlyAudit.directive_rejects outer true rfl rfl⟩

end Await
end Checks.FunctionEarlyAudit
