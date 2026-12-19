import Ecma262.Grammar.FunctionEarlyAudit
import Ecma262.Grammar.PatternEarlyAudit
import Checks.ParameterErrors
import Checks.PatternAudit

namespace Checks.PatternEarlyAudit
open Ecma262 Ecma262.Grammar SourceCode PatternEarlyAudit
open Checks.ClassSyntax (MatchNT left right semi)
open Checks.PatternAudit (arrayLhs lb rb dots forT lp rp ofT pattern)

set_option maxRecDepth 16384
set_option maxHeartbeats 3100000

def spread (k : Rest) : Stream :=
  match k with
  | .property => [left,dots,lb,rb,right]
  | .element => [lb,dots,lb,rb,rb]

def emptyRhs : MatchNT .AssignmentExpression [lb,rb] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [lb,rb]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  iterate 15 prefixRule [lb,rb] leaving rest
  exact arrayLhs (rest := rest) .done

def cover (k : Rest) : MatchNT .LeftHandSideExpression (spread k) := by
  intro ρ args rest out body next
  refine Derivation.call (part := spread k) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  iterate 2 prefixRule (spread k) leaving rest
  cases k with
  | property =>
    refine Derivation.call (part := spread .property) (ts := rest) (r := ⟨[],_,.always⟩)
      (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) ?_ rfl .done
    refine Derivation.call (part := spread .property) (ts := rest) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) (.word (t := left) rfl ?_) rfl .done
    refine Derivation.call (part := [dots,lb,rb]) (ts := right::rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl (.skip (.word (t := right) rfl .done))
    refine Derivation.call (part := [dots,lb,rb]) (ts := right::rest) (r := ⟨[],_,.always⟩)
      (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) ?_ rfl .done
    exact .word (t := dots) rfl (emptyRhs (rest := right::rest) .done)
  | element =>
    refine Derivation.call (part := spread .element) (ts := rest) (r := ⟨[],_,.always⟩)
      (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
    refine Derivation.call (part := spread .element) (ts := rest) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) (.word (t := lb) rfl ?_) rfl .done
    refine Derivation.call (part := [dots,lb,rb]) (ts := rb::rest) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) (.skip ?_) rfl (.word (t := rb) rfl .done)
    prefixRule [dots,lb,rb] leaving (rb::rest)
    exact .word (t := dots) rfl (emptyRhs (rest := rb::rest) .done)

def tokens (k : Rest) := [forT,lp,if k == .property then left else lb,dots,lb,rb,
  if k == .property then right else rb,ofT,lb,rb,rp,semi]

def script (k : Rest) : Parse {} .Script [] (tokens k) := by
  firstRule (tokens k)
  refine .take ?_
  iterate 3 firstRule (tokens k)
  refine Derivation.call (part := tokens k) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (by simp) ?_ rfl .done
  firstRule (tokens k)
  refine Derivation.call (part := tokens k) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
  refine Derivation.call (part := tokens k) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
  cases k <;> refine .word (t := forT) rfl (.word (t := lp) rfl (.look rfl ?_))
  · refine cover .property (rest := [ofT,lb,rb,rp,semi]) (.word (t := ofT) rfl ?_)
    refine emptyRhs (rest := [rp,semi]) (.word (t := rp) rfl ?_)
    refine Derivation.call (part := [semi]) (ts := []) (r := ⟨[],_,.always⟩)
      (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
    firstRule [semi]
    exact .word (t := semi) rfl .done
  · refine cover .element (rest := [ofT,lb,rb,rp,semi]) (.word (t := ofT) rfl ?_)
    refine emptyRhs (rest := [rp,semi]) (.word (t := rp) rfl ?_)
    refine Derivation.call (part := [semi]) (ts := []) (r := ⟨[],_,.always⟩)
      (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
    firstRule [semi]
    exact .word (t := semi) rfl .done

def header (k : Rest) : Parse {} .AssignmentPattern [.off .Yield,.off .Await] (spread k) := by
  cases k with
  | property =>
    firstRule (spread .property)
    refine Derivation.call (part := spread .property) (ts := []) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) (.word (t := left) rfl ?_) rfl .done
    refine Derivation.call (part := [dots,lb,rb]) (ts := [right]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.word (t := dots) rfl ?_) rfl (.word (t := right) rfl .done)
    prefixRule [lb,rb] leaving [right]
    exact arrayLhs (rest := [right]) .done
  | element =>
    refine Derivation.call (part := spread .element) (ts := []) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) ?_ rfl .done
    firstRule (spread .element)
    refine .word (t := lb) rfl (.skip (.take ?_))
    refine Derivation.call (part := [dots,lb,rb]) (ts := [rb]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.word (t := dots) rfl ?_) rfl (.word (t := rb) rfl .done)
    prefixRule [lb,rb] leaving [rb]
    exact arrayLhs (rest := [rb]) .done

def nested (k : Rest) := Checks.PatternAudit.replaceArray (root (header k))

theorem nested_refined (k : Rest) : FullyRefines {} (root (header k)) (nested k) := by
  cases k <;> refine ⟨.production (.cons ?_ .nil),rfl⟩
  all_goals
    refine .production (.cons .unchanged (.cons ?_ (.cons .unchanged .nil)))
    refine .production (.cons .unchanged (.cons ?_ .nil))
    exact .assignment (nt := .DestructuringAssignmentTarget) (before := []) (after := [])
      _ rfl rfl pattern .unchanged .nil

def resolved (k : Rest) := (root (script k)).fold fun node below =>
  match node with
  | .production .ForInOfStatement ts env [f,l,_,op,rhs,r,b] =>
    Node.production .ForInOfStatement ts env [f,l,nested k,op,rhs,r,b]
  | .production nt ts env _ => .production nt ts env below
  | _ => node

theorem refined (k : Rest) : FullyRefines {} (root (script k)) (resolved k) := by
  cases k
  all_goals
    refine ⟨?_,rfl⟩
    iterate 7 refine .production (.cons ?_ .nil)
  · exact .assignment (nt := .ForInOfStatement) (before := [.terminal [forT],.terminal [lp]])
      _ rfl rfl (header .property) (nested_refined .property).refines
      (.cons .unchanged (.cons .unchanged (.cons .unchanged (.cons .unchanged .nil))))
  · exact .assignment (nt := .ForInOfStatement) (before := [.terminal [forT],.terminal [lp]])
      _ rfl rfl (header .element) (nested_refined .element).refines
      (.cons .unchanged (.cons .unchanged (.cons .unchanged (.cons .unchanged .nil))))

theorem text (k : Rest) : ASI.RefinedText {} .Script [] (rawTokens (tokens k)) (resolved k) := by
  have scan : FunctionEarlyAudit.Scanner.check true (tokens k) = true := by cases k <;> decide +kernel
  obtain ⟨_,lex⟩ := FunctionEarlyAudit.Scanner.scan (before := []) scan rfl
  cases k
  · refine .parsed lex (script .property) ?_ (refined .property)
    iterate 12 refine .copy (fun h => Bool.false_ne_true h.1) ?_
    exact .finish
  · refine .parsed lex (script .element) ?_ (refined .element)
    iterate 12 refine .copy (fun h => Bool.false_ne_true h.1) ?_
    exact .finish

/-- for([...[]]of[]); is accepted through the scanner, ASI, both
generated AssignmentPattern reparses, and all Script checks. -/
theorem accepted :
    Accepted .script {} (rawTokens (tokens .element)) (resolved .element) :=
  ⟨text _,rfl,Grammar.FunctionEarlyAudit.expressions rfl rfl⟩

/-- The object version for({...[]}of[]); reaches the same nested
pattern through valid grammar and refinement, then fails at the outer
rest property. This is a static error and not a parse failure. -/
theorem rejected :
    ASI.RefinedText {} .Script [] (rawTokens (tokens .property)) (resolved .property) ∧
    check .script {} (resolved .property) = .error .syntaxError ∧
    validExpressions {} false (nested .property) = .error .syntaxError := ⟨text _,rfl,rfl⟩

open Checks.ParameterErrors (x comma bindingX)
open Checks.ClassSyntax (varToken eqToken)
open Checks.PatternAudit (thisT thisRhs)

theorem bad_suffix (c : Config) (a : List Argument) :
    ¬ Nonempty (Parse c .BindingPattern a [lb,dots,x,comma,rb]) ∧
    ¬ Nonempty (Parse c .BindingPattern a [lb,dots,x,eqToken,thisT,rb]) := by
  have plain : Plain x := ⟨120,[],rfl,by decide,by decide⟩
  exact ⟨no_binding rfl rfl plain _ _ _,no_binding rfl rfl plain _ _ _⟩

def binding := [lb,x,eqToken,thisT,comma,comma,dots,lb,rb,rb]
def defaultTail := [eqToken,thisT,semi]

def matchBinding : MatchNT .BindingPattern binding := by
  intro ρ args rest out body next
  refine Derivation.call (part := binding) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl next
  refine Derivation.call (part := binding) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) (.word (t := lb) rfl ?_) rfl .done
  let suffix := [comma,comma,dots,lb,rb,rb] ++ rest
  refine Derivation.call (part := [x,eqToken,thisT]) (ts := suffix) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := comma) rfl (.take ?_))
  · prefixRule [x,eqToken,thisT] leaving suffix
    refine .skip ?_
    iterate 2 prefixRule [x,eqToken,thisT] leaving suffix
    refine bindingX (rest := eqToken::thisT::suffix) (.take ?_)
    prefixRule [eqToken,thisT] leaving suffix
    exact .word (t := eqToken) rfl (thisRhs (rest := suffix) .done)
  · refine Derivation.call (part := [comma]) (ts := dots::lb::rb::rb::rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.word (t := comma) rfl .done) rfl (.take ?_)
    refine Derivation.call (part := [dots,lb,rb]) (ts := rb::rest) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) (.word (t := dots) rfl ?_) rfl (.word (t := rb) rfl .done)
    refine Derivation.call (part := [lb,rb]) (ts := rb::rest) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) ?_ rfl .done
    prefixRule [lb,rb] leaving (rb::rest)
    exact .word (t := lb) rfl (.skip (.skip (.word (t := rb) rfl .done)))

def varTokens := varToken :: (binding ++ defaultTail)
def varScript : Parse {} .Script [] varTokens := by
  firstRule varTokens
  refine .take ?_
  iterate 3 firstRule varTokens
  refine Derivation.call (part := varTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  firstRule varTokens
  refine .word (t := varToken) rfl ?_
  let declaration := binding ++ [eqToken,thisT]
  refine Derivation.call (part := declaration) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := semi) rfl .done)
  refine Derivation.call (part := declaration) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (matchBinding (rest := defaultTail) ?_) rfl .done
  prefixRule [eqToken,thisT] leaving [semi]
  exact .word (t := eqToken) rfl (thisRhs (rest := [semi]) .done)

/-- var[x=this,,...[]]=this; includes a default, an elision, an array
rest pattern and the distinct mandatory variable initializer. -/
theorem var_accepted :
    Accepted .script {} (rawTokens varTokens) (root varScript) ∧
    varDeclaredNames (root varScript) = .ok [Runtime.lit "x"] := by
  have scan : FunctionEarlyAudit.Scanner.check true varTokens = true := by decide +kernel
  obtain ⟨_,lex⟩ := FunctionEarlyAudit.Scanner.scan (before := []) scan rfl
  refine ⟨⟨?_,rfl,Grammar.FunctionEarlyAudit.expressions rfl rfl⟩,rfl⟩
  refine .parsed lex varScript ?_ ⟨.unchanged,rfl⟩
  iterate 14 refine .copy (fun h => Bool.false_ne_true h.1) ?_
  exact .finish

end Checks.PatternEarlyAudit
