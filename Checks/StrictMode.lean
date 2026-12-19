import Ecma262.Runtime.StrictMode
import Checks.Contains
import Checks.ASI

namespace Checks.AnnexC
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.AnnexC
open Checks.Contains (prod token strictDirective)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def web : Config := {annexB := true}

def octal (env : Env) :
    Derivation web (productions web) env [.call .LegacyOctalEscapeSequence []]
      (input [49]) [] := by
  refine .call (part := input [49]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine .call (part := input [49]) (ts := []) (r := ⟨[],_,.exclude [[48]]⟩)
    (.head _) (by simp) ?_ rfl (.look ?_ .done)
  · refine .call (part := input [49]) (ts := []) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) ?_ rfl .done
    exact .chars (ps := [49]) (ts := []) rfl .done
  · exact rfl

def legacy : Parse web .EscapeSequence [] (input [49]) := by
  exact .call (part := input [49]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) (octal _) rfl .done

def decimalEscape : Parse web .EscapeSequence [] (input [56]) := by
  refine .call (part := input [56]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
  exact .call (part := input [56]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.chars (ps := [56]) (ts := []) rfl .done) rfl .done

def regexpEscape : Parse web .CharacterEscape [] (input [49]) := by
  exact .call (part := input [49]) (ts := [])
    (r := ⟨[(.UnicodeMode,false)],[.call .LegacyOctalEscapeSequence []],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) (by simp; rfl)
    (octal _) rfl .done

/-- Both prohibited alternatives are checked at their EscapeSequence
parent. The identical octal grammar is still available under the regexp
CharacterEscape production, independently of source strictness. -/
theorem escape_parents :
    forEachWithMode true (root legacy) (Conformance.strictNode web) = .error .syntaxError ∧
    forEachWithMode true (root decimalEscape) (Conformance.strictNode web) = .error .syntaxError ∧
    forEachWithMode false (root legacy) (Conformance.strictNode web) = .ok () ∧
    forEachWithMode false (root decimalEscape) (Conformance.strictNode web) = .ok () ∧
    forEachWithMode true (root regexpEscape) (Conformance.strictNode web) = .ok () :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

open Checks.ASI.SourceCheck (Name longer)

private def eEscape : Name [92,117,48,48,54,53] := by
  intro ρ rest out body next
  refine .call (part := input [92,117,48,48,54,53]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine .call (part := input [92,117,48,48,54,53]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.chars (ps := [92]) (ts := input [117,48,48,54,53] ++ rest) rfl ?_) rfl .done
  refine .call (part := input [117,48,48,54,53]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.chars (ps := [117]) (ts := input [48,48,54,53] ++ rest) rfl ?_) rfl .done
  refine .call (part := input [48,48,54,53]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine .call (part := input [48]) (ts := input [48,54,53] ++ rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.chars (ps := [48]) (ts := input [48,54,53] ++ rest) rfl .done) rfl ?_
  refine .call (part := input [48]) (ts := input [54,53] ++ rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.chars (ps := [48]) (ts := input [54,53] ++ rest) rfl .done) rfl ?_
  refine .call (part := input [54]) (ts := input [53] ++ rest) (r := ⟨[],[.chars [54]],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail)
    (by simp) (.chars (ps := [54]) (ts := input [53] ++ rest) rfl .done) rfl ?_
  exact .call (part := input [53]) (ts := rest) (r := ⟨[],[.chars [53]],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail)
    (by simp) (.chars (ps := [53]) (ts := rest) rfl .done) rfl .done

def escapedToken : Token := {text := [92,117,48,48,54,53,118,97,108]}
def escapedName : Name escapedToken.text :=
  longer (longer (longer eEscape 118 rfl) 97 rfl) 108 rfl

def identifier : Parse {} .Identifier [] [escapedToken] := by
  exact .call (part := [escapedToken]) (ts := []) (r := ⟨[],_,.exclude ReservedWord⟩)
    (.head _) (by simp) (.token (t := escapedToken) (escapedName (rest := []) .done) .done) rfl .done

def binding := prod .BindingIdentifier [root identifier]
def reference := prod .IdentifierReference [root identifier]

theorem escaped_names :
    validIdentifier false false binding = true ∧ validIdentifier true false binding = false ∧
    validIdentifier true false reference = true ∧
    assignmentTargetType true true reference = .invalid ∧
    assignmentTargetType false true reference = .simple := ⟨rfl,rfl,rfl,rfl,rfl⟩

def catchTokens := [token "catch",token "(",escapedToken,token ")",token "{",token "}"]

/-- A complete catch clause containing a Unicode-escaped eval identifier.
The configurable legacy catch-var exception cannot relax the binding rule. -/
def catcher : Parse {} .Catch [] catchTokens := by
  let rest := [token ")",token "{",token "}"]
  refine .call (part := catchTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (.word rfl ?_)) rfl .done
  refine .call (part := [escapedToken]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl ?_)
  · refine .call (part := [escapedToken]) (ts := rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
    exact .call (part := [escapedToken]) (ts := rest) (r := ⟨[],_,.exclude ReservedWord⟩)
      (.head _) (by simp) (.token (t := escapedToken) (escapedName (rest := []) .done) .done) rfl .done
  · exact .call (part := [token "{",token "}"]) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.word rfl (.skip (.word rfl .done))) rfl .done

theorem eval_catch :
    validStatements {} false true (root catcher) = .ok () ∧
    validStatements {strict := true} false true (root catcher) = .error .syntaxError :=
  ⟨rfl,rfl⟩

/-- Parse the complete string literal "\\8" under the actual lexical
grammar. Its legality depends on the directive prologue, which can
contain a later Use Strict Directive. -/
def earlier : Parse web .StringLiteral [] (input [34,92,56,34]) := by
  refine .call (part := input [34,92,56,34]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.chars (ps := [34]) (ts := input [92,56,34]) rfl (.take ?_)) rfl .done
  refine .call (part := input [92,56]) (ts := input [34]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.chars (ps := [34]) (ts := []) rfl .done)
  refine .call (part := input [92,56]) (ts := input [34]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp)
    (.chars (ps := [92]) (ts := input [56,34]) rfl ?_) rfl (.skip .done)
  refine .call (part := input [56]) (ts := input [34]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
  exact .call (part := input [56]) (ts := input [34]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.chars (ps := [56]) (ts := input [34]) rfl .done) rfl .done

def earlierList : Node :=
  let literal := Node.token .StringLiteral {text := [34,92,56,34]} [root earlier]
  prod .StatementList [prod .StatementListItem [prod .Statement [prod .ExpressionStatement
    [prod .Expression [prod .Literal [literal]],Checks.Contains.lit ";"]]]]

def laterDirective := prod .Script [prod .ScriptBody [
  prod .StatementList [earlierList,strictDirective]]]

theorem earlier_literal :
    hasUseStrictDirective laterDirective = true ∧
    validExpressions web false earlierList = .ok () ∧
    validExpressions web false laterDirective = .error .syntaxError ∧
    forEachWithStrictness .script laterDirective (Conformance.strictNode web) = .error .syntaxError :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem direct_vs_indirect :
    forEachWithStrictness (.eval true true) earlierList (Conformance.strictNode web) =
      .error .syntaxError ∧
    forEachWithStrictness (.eval false true) earlierList (Conformance.strictNode web) = .ok () ∧
    forEachWithStrictness (.dynamicFunction laterDirective) earlierList
      (Conformance.strictNode web) = .error .syntaxError := ⟨rfl,rfl,rfl⟩

end Checks.AnnexC
