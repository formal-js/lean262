import Ecma262.Runtime.StatementAudit.BindingPatterns
import Checks.BindingsCore
import Checks.Declarations

namespace Checks.BindingPatterns
open Ecma262 Ecma262.Grammar Ecma262.Runtime StatementAudit ExpressionCoverage
open Checks.ClassSyntax (bindingC binding varToken eqToken semi className)
open Checks.PatternAudit (variableTokens declaration nested nestedBinding thisT nestedProgram)
open Checks.BindingsCore (closed initialized)
open Checks.AtomSupport (context input_of_parse valid)
open Runtime.StatementAudit.BindingPatterns
open Runtime.SourceAgreement (spanned_root)

set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

variable (r : Realm) (path : List Nat)

/-- The rest target of the outer array is itself an object with
a shorthand property and a default initializer. -/
theorem nested_code :
    ∃ b : IR.Pattern, b.names = [className] ∧
      Patterns.Gives (context r false) path (root nested) (.pattern (.binding b)) ∧
      b = nestedProgram := by
  have p : Input (context r false) .BindingPattern (root nested) :=
    input_of_parse (ctx := context r false) nested [] (valid rfl rfl)
  obtain ⟨b,names,code⟩ := pattern p (.of_core rfl (aligned_of_spanned (spanned_root nested)) rfl) path
  have exactCode : Patterns.Gives (context r false) path (root nested)
      (.pattern (.binding (nestedProgram))) := rfl
  have eq := code.symm.trans exactCode
  cases eq
  exact ⟨_,rfl,code,rfl⟩

/-- Both keyword alternatives are legitimate in this non-strict,
non-module context. Their original spans give the same spelling as
the terminal children even when read through two different decoders. -/
theorem object_names :
    let x := root Checks.Declarations.pattern
    ∃ b : IR.Pattern, b.names = [Checks.Declarations.y,Checks.Declarations.a] ∧
      Patterns.Gives (context r false) path x (.pattern (.binding b)) := by
  have p : Input (context r false) .ObjectBindingPattern (root Checks.Declarations.pattern) :=
    input_of_parse (ctx := context r false) Checks.Declarations.pattern [] (valid rfl rfl)
  obtain ⟨_,done,out⟩ := build p (by decide) (.self _)
    (.of_core rfl (aligned_of_spanned (spanned_root _)) rfl) path
  cases out with
  | object names =>
    exact ⟨_,Except.ok.inj (names.symm.trans Checks.Declarations.rest_after_property),done⟩

def decl : Parse {} .VariableStatement [] variableTokens := by
  refine Derivation.call (part := variableTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := varToken) rfl ?_) rfl .done
  refine Derivation.call (part := declaration) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  refine Derivation.call (part := declaration) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (nestedBinding (rest := [eqToken,thisT,semi]) ?_) rfl .done
  exact initialized Checks.PatternAudit.thisRhs (rest := [semi]) .done

theorem declaration_ready (y : Node) :
    (root decl).contains .BindingPattern = true ∧
    Bindings.Ready (closed r) {} (root decl) y ⟨root decl,path,false⟩ .VariableStatement := by
  let ctx := ExpressionCoverage.script (closed r) {} (root decl)
  have p : Input ctx .VariableStatement (root decl) :=
    input_of_parse (ctx := ctx) decl [] (valid rfl rfl)
  refine ⟨rfl,Bindings.patterns_within p (.self _) (aligned_of_spanned (spanned_root decl)) ?_⟩
  exact fun _ here => core_typed rfl here (by decide) (by decide)

open Checks.Declarations (yieldTok)

def keyword : Parse {} .BindingIdentifier [] [yieldTok] :=
  .call (part := [yieldTok]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word rfl .done) rfl .done

/-- An arbitrary mask is stronger than ASI. It can erase a keyword
from a node span while leaving its syntactic terminal untouched.
The expression validity check alone does not rule out that artifact. -/
def erased := ASI.restoreSpans [true] (root keyword)

theorem not_aligned : ¬ Aligned erased := by
  have names : boundNames erased = .ok [Checks.Declarations.y] := rfl
  intro validSpans
  obtain ⟨name,eq,decoded⟩ := validSpans erased (.self _) rfl _ names
  cases eq
  have no : identifierStringValue erased ≠ some Checks.Declarations.y := by decide
  exact no decoded

theorem not_an_asi_result {c : Config} {args : List Argument} {src : Source} {k : NT} :
    ¬ ASI.RefinedText c k args src erased := by
  intro d
  exact not_aligned (aligned d (.self _))

theorem mask_matters :
    Input (context r false) .BindingIdentifier erased ∧
    boundNames erased = .ok [Checks.Declarations.y] ∧ ¬ Aligned erased :=
  ⟨input_of_parse (ctx := context r false) keyword [true] (valid rfl rfl),rfl,not_aligned⟩

end Checks.BindingPatterns
