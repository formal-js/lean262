import Ecma262.Runtime.StatementAudit.BindingsCore
import Checks.AtomSupport
import Checks.PatternAudit
import Checks.ArgumentAudit

namespace Checks.BindingsCore
open Ecma262 Ecma262.Grammar Ecma262.Runtime StatementAudit ExpressionCoverage
open Checks.ClassSyntax (MatchNT bindingC binding varToken eqToken semi className)
open Checks.PatternAudit (thisT thisRhs rhs)
open Checks.ArgumentAudit (comma nullRhs)
open Checks.CallAudit (nullT)

set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

def initialized {ts : Grammar.Stream} (value : MatchNT .AssignmentExpression ts) :
    MatchNT .Initializer (eqToken :: ts) := by
  intro ρ args rest out body next
  refine Derivation.call (part := eqToken :: ts) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := eqToken) rfl ?_) rfl next
  exact value (rest := rest) .done

def variableEntry {ts : Grammar.Stream} (value : MatchNT .AssignmentExpression ts) :
    MatchNT .VariableDeclaration (binding :: eqToken :: ts) := by
  intro ρ args rest out body next
  refine Derivation.call (part := binding :: eqToken :: ts) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  exact bindingC (rest := eqToken :: (ts ++ rest)) (.take (initialized value (rest := rest) .done))

/-- Repeated var names on opposite sides of a comma. Each initializer
has its own production, with the full unconsumed suffix. -/
def body := [binding,eqToken,nullT,comma,binding,eqToken,thisT]

def parsed : Parse {} .VariableStatement [] (varToken :: (body ++ [semi])) := by
  refine Derivation.call (part := varToken :: (body ++ [semi])) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl ?_) rfl .done
  refine Derivation.call (part := body) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl (.word rfl .done)
  refine Derivation.call (part := [binding,eqToken,nullT]) (ts := [comma,binding,eqToken,thisT,semi])
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.word rfl ?_)
  · exact variableEntry nullRhs (rest := [comma,binding,eqToken,thisT,semi]) .done
  · exact variableEntry thisRhs (rest := [semi]) .done

def constant : Token := {text := [99,111,110,115,116]}

def constDecl : Parse {} .LexicalDeclaration [.on .In] [constant,binding,eqToken,thisT,semi] := by
  firstRule [constant,binding,eqToken,thisT,semi]
  refine Derivation.call (part := [constant]) (ts := [binding,eqToken,thisT,semi])
    (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) (.word rfl .done) rfl ?_
  refine Derivation.call (part := [binding,eqToken,thisT]) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  prefixRule [binding,eqToken,thisT] leaving [semi]
  exact bindingC (rest := [eqToken,thisT,semi]) (.take (initialized thisRhs (rest := [semi]) .done))

private theorem input {ctx : Context} (d : Parse ctx.grammar k params tokens) (mask : List Bool)
    (valid : Valid ctx (ASI.restoreSpans mask (root d))) :
    Input ctx k (ASI.restoreSpans mask (root d)) := by
  refine ⟨?_,valid⟩
  cases d with
  | call r on d checked last =>
    cases last
    simp only [root,List.append_nil]
    exact .make ⟨_,r,on,checked,d,rfl⟩ .unchanged mask

def mask : List Bool := List.replicate 8 false ++ [true]
def restored := ASI.restoreSpans mask (root parsed)
def lexical := root constDecl
def closed (r : Realm) := {r with browser := false}

variable (r : Realm) (path : List Nat) (y : Node)

theorem repeated :
    restored.span = varToken :: body ∧
    boundNames restored = .ok [className,className] ∧
    Bindings.Ready (closed r) {} restored y ⟨restored,path,false⟩ .VariableStatement := by
  have p : Input (ExpressionCoverage.script (closed r) {} restored) .VariableStatement restored :=
    input (ctx := ExpressionCoverage.script (closed r) {} restored) parsed mask
      (Checks.AtomSupport.valid rfl rfl)
  exact ⟨rfl,rfl,Bindings.ready_within p (.self _) rfl rfl⟩

theorem initialized_const :
    boundNames lexical = .ok [className] ∧ isConstantDeclaration lexical = .ok true ∧
    Bindings.Ready (closed r) {} lexical y ⟨lexical,path,false⟩ .LexicalDeclaration := by
  have p : Input (ExpressionCoverage.script (closed r) {} lexical) .LexicalDeclaration lexical :=
    input (ctx := ExpressionCoverage.script (closed r) {} lexical) constDecl []
      (Checks.AtomSupport.valid rfl rfl)
  exact ⟨rfl,rfl,Bindings.ready_within p (.self _) rfl rfl⟩

def thisEntry : List JSString × IR.Binding :=
  ([className],.identifier className (some rhs.code))

def nullEntry : List JSString × IR.Binding :=
  ([className],.identifier className (some (.literal .null)))

/-- Only the source spans lose the inserted semicolon. Both original
initializers remain in order, including the second assignment to C. -/
theorem variable_result :
    DeclarationAudit.compile (closed r) {} {} path restored =
      .ok (.body (ScriptSyntax.variables false [nullEntry,thisEntry])) := by rfl

theorem lexical_result :
    DeclarationAudit.compile (closed r) {} {} path lexical =
      .ok (.body (DeclarationAudit.lexicalBody false .constant [thisEntry])) := by rfl

end Checks.BindingsCore
