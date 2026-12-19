import Ecma262.Runtime.ExpressionSource
import Checks.ClassSyntax
import Checks.Expression
import Ecma262.Grammar.SourceCode

namespace Checks.PatternAudit
open Ecma262 Ecma262.Grammar Ecma262.Runtime
open Checks.ClassSyntax (MatchNT bindingC binding eqToken semi)
set_option maxRecDepth 16384
set_option maxHeartbeats 450000

def lb : Token := {text := [91]}
def rb : Token := {text := [93]}
def thisT : Token := {text := [116,104,105,115]}

/-- A real expression using every link of the precedence chain. -/
def thisRhs : MatchNT .AssignmentExpression [thisT] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [thisT]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  iterate 19 prefixRule [thisT] leaving rest
  exact .word (t := thisT) rfl .done

def arrayLhs : MatchNT .LeftHandSideExpression [lb,rb] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [lb,rb]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  iterate 2 prefixRule [lb,rb] leaving rest
  refine Derivation.call (part := [lb,rb]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
  prefixRule [lb,rb] leaving rest
  exact .word (t := lb) rfl (.skip (.word (t := rb) rfl .done))

def tokens := [lb,rb,eqToken,thisT,semi]

def script : Parse {} .Script [] tokens := by
  firstRule tokens
  refine .take ?_
  iterate 3 firstRule tokens
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
  firstRule tokens
  refine .look rfl ?_
  refine Derivation.call (part := [lb,rb,eqToken,thisT]) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := semi) rfl .done)
  refine Derivation.call (part := [lb,rb,eqToken,thisT]) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) ?_ rfl .done
  exact arrayLhs (rest := [eqToken,thisT,semi]) (.word rfl (thisRhs (rest := [semi]) .done))

def pattern : Parse {} .AssignmentPattern [.off .Yield,.off .Await] [lb,rb] := by
  refine Derivation.call (part := [lb,rb]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  firstRule [lb,rb]
  exact .word (t := lb) rfl (.skip (.skip (.word (t := rb) rfl .done)))

def replaceArray (tree : Node) : Node :=
  tree.fold fun node below =>
    match node with
    | .production nt ts env _ =>
      if nt == .LeftHandSideExpression && isDestructuring node then root pattern
      else .production nt ts env below
    | _ => node

def refined := replaceArray (root script)

theorem refinement : FullyRefines {} (root script) refined := by
  refine ⟨?_,rfl⟩
  iterate 5 refine .production (.cons ?_ .nil)
  refine .production (.cons ?_ (.cons .unchanged .nil))
  refine .production (.cons ?_ .nil)
  exact .assignment (nt := .AssignmentExpression) (before := []) _ rfl rfl pattern
    .unchanged (.cons .unchanged (.cons .unchanged .nil))

theorem same_source :
    sourceText (root script).span = [91,93,61,116,104,105,115,59] ∧
    (root script).span = refined.span ∧
    runtimeCoversReady (root script) = false ∧ runtimeCoversReady refined = true :=
  ⟨rfl, refinement.refines.span, rfl,rfl⟩

theorem resolved :
    SourceCode.check .script {} refined = .ok () := by rfl

variable (r : Realm)

theorem translated (id : Nat) :
    (ScriptSyntax.evaluateRefined r {} id script refined refinement.refines).toOption.isSome = true :=
  by rfl

theorem raw_requires_witness (id : Nat) :
    ScriptSyntax.evaluate r {} id script = .error (.unsupported (some .AssignmentPattern)) := by rfl


def expression : Parse {} .Expression [.on .In] [lb,rb,eqToken,thisT] := by
  firstRule [lb,rb,eqToken,thisT]
  refine Derivation.call (part := [lb,rb,eqToken,thisT]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) ?_ rfl .done
  exact arrayLhs (rest := [eqToken,thisT]) (.word rfl (thisRhs (rest := []) .done))

def resolvedExpr := replaceArray (root expression)

theorem refined_expression : FullyRefines {} (root expression) resolvedExpr := by
  refine ⟨.production (.cons ?_ .nil),rfl⟩
  exact .assignment (nt := .AssignmentExpression) (before := []) _ rfl rfl pattern
    .unchanged (.cons .unchanged (.cons .unchanged .nil))

def rhs : Syntax.Expr := {code := .this}
def emptyPattern : IR.Pattern := .array false [] 0 none
def program : Syntax.Expr := {code := .destructure emptyPattern rhs.code}

theorem expression_refined :
    ScriptSyntax.expressionRefined r {} expression resolvedExpr refined_expression =
      .ok (program.eval r) := by rfl

theorem expression_coverage :
    Syntax.expression r false expression = .error (.unsupported (some .AssignmentPattern)) ∧
    Syntax.translate r {} false resolvedExpr = .error (.unsupported (some .ArrayAssignmentPattern)) ∧
    ScriptSyntax.translateBody r {} {} resolvedExpr = .ok (.expr program) :=
  ⟨rfl,rfl,rfl⟩

/-- The empty pattern still closes the iterator. No step or access to
a result's value occurs before the lookup of return. -/
theorem execution {δ : Dispatch} {h h₁ h₂ h₃ : Heap} {v next : Value} {obj : ObjectId}
    (got : Runs δ h (evalValue r (rhs.eval r)) h₁ (.ok v))
    (iterator : Runs δ h₁ (getSyncIterator r v) h₂ (.ok ⟨obj,next,false⟩))
    (noReturn : Executes δ h₂ (.invoke obj (.get (key "return") (.object obj))) h₃
      (.ok .undefined)) :
    Runs δ h (program.eval r) h₃ (.ok (.value v)) := by
  apply Runs.bind_normal got
  have assigned : Runs δ h₁ (emptyPattern.denote r v none) h₃ (.ok ()) := by
    apply Runs.bind_normal iterator
    simp only [Destructuring.iteratorElements,Destructuring.elision,
      Std.Legacy.Range.forIn_eq_forIn_range']
    refine .step noReturn ?_
    exact .done
  apply Runs.bind_normal assigned
  exact .done

def dots : Token := {text := [46,46,46]}
def comma : Token := {text := [44]}

/-- The two rest productions use the same target grammar. A rest
property has an additional early error for a nested pattern. -/
def restProperty : Parse {} .AssignmentRestProperty [] [dots,lb,rb] := by
  firstRule [dots,lb,rb]
  refine .word (t := dots) rfl ?_
  firstRule [lb,rb]
  exact arrayLhs (rest := []) .done

def restElement : Parse {} .AssignmentRestElement [] [dots,lb,rb] := by
  firstRule [dots,lb,rb]
  refine .word (t := dots) rfl ?_
  firstRule [lb,rb]
  exact arrayLhs (rest := []) .done

theorem rest_refinements :
    FullyRefines {} (root restProperty) (replaceArray (root restProperty)) ∧
    FullyRefines {} (root restElement) (replaceArray (root restElement)) := by
  constructor <;> refine ⟨.production (.cons .unchanged (.cons ?_ .nil)),rfl⟩
  all_goals
    exact .assignment (nt := .DestructuringAssignmentTarget) (before := []) (after := [])
      _ rfl rfl pattern .unchanged .nil

theorem rest_errors :
    let property := replaceArray (root restProperty)
    let element := replaceArray (root restElement)
    validExpressions {} false property = .error .syntaxError ∧
    validExpressions {} false element = .ok () ∧
    ScriptSyntax.translateBody r {} {} property = .error .syntaxError ∧
    ScriptSyntax.translateBody r {} {} element =
      .ok (.pattern (.rest (.assignment (.array false [] 0 none)))) :=
  ⟨rfl,rfl,rfl,rfl⟩

open Checks.ClassSyntax (left right className)
def innerTokens := [left,binding,eqToken,thisT,right]

/-- Nested object binding with a default initializer in an array rest
element. The name and ContainsExpression flag must propagate twice. -/
def inner : MatchNT .BindingPattern innerTokens := by
  intro ρ args rest out body next
  refine Derivation.call (part := innerTokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := innerTokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) (.word (t := left) rfl ?_) rfl .done
  refine Derivation.call (part := [binding,eqToken,thisT]) (ts := right::rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.skip (.word rfl .done))
  iterate 2 prefixRule [binding,eqToken,thisT] leaving (right::rest)
  refine bindingC (rest := eqToken :: thisT :: right :: rest) (.take ?_)
  refine Derivation.call (part := [eqToken,thisT]) (ts := right::rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := eqToken) rfl ?_) rfl .done
  exact thisRhs (rest := right::rest) .done

def nestedTokens := lb :: comma :: dots :: (innerTokens ++ [rb])

def nestedBinding : MatchNT .BindingPattern nestedTokens := by
  intro ρ args rest out body next
  refine Derivation.call (part := nestedTokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl next
  prefixRule nestedTokens leaving rest
  refine .word (t := lb) rfl (.take ?_)
  refine Derivation.call (part := [comma]) (ts := dots :: (innerTokens ++ rb :: rest))
    (r := ⟨[],_,.always⟩) (.head _) (by simp) (.word rfl .done) rfl (.take ?_)
  refine Derivation.call (part := dots :: innerTokens) (ts := rb::rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word (t := dots) rfl ?_) rfl (.word rfl .done)
  exact inner (rest := rb::rest) .done

def nested : Parse {} .BindingPattern [] nestedTokens := nestedBinding (rest := []) .done

def innerProgram : IR.Pattern :=
  .object false [.mk (.text className) (.mk (.bindingName className) (some .this))] none

def nestedProgram : IR.Pattern := .array false [] 1 (some (.binding innerProgram))

theorem nested_binding :
    boundNames (root nested) = .ok [className] ∧
    SourceCode.checkTree {} {} (root nested) = .ok () ∧
    ScriptSyntax.translateBody r {} {} (root nested) = .ok (.pattern (.binding nestedProgram)) ∧
    nestedProgram.names = [className] ∧ nestedProgram.containsExpression = true :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

open Checks.ClassSyntax (varToken)
def declaration := nestedTokens ++ [eqToken,thisT]
def variableTokens := varToken :: (declaration ++ [semi])

def variableScript : Parse {} .Script [] variableTokens := by
  firstRule variableTokens
  refine .take ?_
  iterate 3 firstRule variableTokens
  refine Derivation.call (part := variableTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  firstRule variableTokens
  refine .word (t := varToken) rfl ?_
  refine Derivation.call (part := declaration) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  refine Derivation.call (part := declaration) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (nestedBinding (rest := [eqToken,thisT,semi]) ?_) rfl .done
  prefixRule [eqToken,thisT] leaving [semi]
  exact .word (t := eqToken) rfl (thisRhs (rest := [semi]) .done)

theorem variable_scope :
    SourceCode.check .script {} (root variableScript) = .ok () ∧
    varDeclaredNames (root variableScript) = .ok [className] ∧
    (ScriptSyntax.scriptBody r {} variableScript).map (fun body =>
      body.variables.flatMap IR.VarDecl.names) = .ok [className] := by
  exact ⟨rfl,rfl,rfl⟩

def forT : Token := {text := [102,111,114]}
def lp : Token := {text := [40]}
def rp : Token := {text := [41]}
def ofT : Token := {text := [111,102]}
def spacedThis : Token := {thisT with leading := [32]}
def loopTokens := [forT,lp,lb,rb,ofT,spacedThis,rp,semi]

def loop : Parse {} .ForInOfStatement [] loopTokens := by
  refine Derivation.call (part := loopTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
  refine .word (t := forT) rfl (.word (t := lp) rfl (.look rfl ?_))
  refine arrayLhs (rest := [ofT,spacedThis,rp,semi]) (.word rfl ?_)
  refine Derivation.call (part := [spacedThis]) (ts := [rp,semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl ?_)
  · iterate 19 prefixRule [spacedThis] leaving [rp,semi]
    exact .word (t := spacedThis) rfl .done
  · refine Derivation.call (part := [semi]) (ts := []) (r := ⟨[],_,.always⟩)
      (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
    firstRule [semi]
    exact .word (t := semi) rfl .done

theorem loop_refinement :
    FullyRefines {} (root loop) (replaceArray (root loop)) := by
  refine ⟨?_,rfl⟩
  exact .assignment (nt := .ForInOfStatement) (before := [.terminal [forT],.terminal [lp]])
    _ rfl rfl pattern .unchanged
    (.cons .unchanged (.cons .unchanged (.cons .unchanged (.cons .unchanged .nil))))

theorem loop_assigns :
    SourceCode.checkTree {} {} (replaceArray (root loop)) = .ok () ∧
    ScriptSyntax.translateBody r {} {} (root loop) = .error (.unsupported (some .AssignmentPattern)) ∧
    (ScriptSyntax.translateBody r {} {} (replaceArray (root loop))).toOption.isSome = true := by
  exact ⟨rfl,rfl,rfl⟩

end Checks.PatternAudit
