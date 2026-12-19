module

public import Ecma262.Grammar.Chart.SingleExpression.Longest
public import Ecma262.Grammar.Chart.SingleExpression.Weight
public import Ecma262.Grammar.Chart.Source
public import Ecma262.Grammar.JSONScript.Structure

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart.SingleExpression
open ASI JSONScript

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {c : Config} {tail : Source}

/-- The emitted token retains its actual leading source characters. -/
def token (tail lead : Source) : Token := ⟨47::tail,containsLT lead,lead⟩

def semicolon (gap : Source) : Token := ⟨[59],containsLT gap,gap⟩

private def expression (lead : Source) (p : Parse c .RegularExpressionLiteral [] (input (47::tail))) :
    Build c .Expression [token tail lead] := by
  refine Build.expression (Build.assignment (Build.unary (Build.token _ ?_ p)))
  iterate 10 apply List.Mem.tail
  exact .head _

/-- Follow the expression chain of the generated grammar. Check the
actual ExpressionStatement lookahead and put the semicolon in that
production. No extra EmptyStatement is needed. -/
def parseWith (args : List Argument) (lead gap : Source)
    (p : Parse c .RegularExpressionLiteral [] (input (47::tail))) :
    Parse c .Script args [token tail lead,semicolon gap] := by
  refine Build.parse (Build.script ⟨_,.head _,?_⟩) args
  intro env rest
  refine .look ?_ ((expression lead p).call (.word rfl .done))
  rfl

private theorem roles_eq (args : List Argument) (lead gap : Source)
    (p : Parse c .RegularExpressionLiteral [] (input (47::tail))) :
    roles .other (parseWith args lead gap p) = [.other,.other] := by
  simp only [parseWith,Build.parse,Build.script,expression,Build.expression,Build.assignment,
    Build.unary,Build.token,Build.chain,Build.call,roles,List.append_nil]
  rfl

private theorem first (lead tail : Source) (rest : Stream) :
    ¬mandatory c .Script args [] (token tail lead) rest := by
  intro h
  have hit := Restricted.necessary h.2.1
  contradiction

/-- A leading line break cannot mandate insertion before a regexp.
The one original token does require an EOF insertion. -/
theorem inserted (args : List Argument) (lead : Source)
    (p : Parse c .RegularExpressionLiteral [] (input (47::tail))) :
    Steps c .Script args [] [token tail lead] [token tail lead,semi] [false,true]
      (roles .other (parseWith args lead [] p)) := by
  rw [roles_eq]
  exact .copy (first lead tail _) (.eof (incomplete (fun h => by cases h)) rfl)

/-- A line break in the intervening trivia never adds a second
semicolon before the one written by the source. -/
theorem explicit (args : List Argument) (lead gap : Source)
    (p : Parse c .RegularExpressionLiteral [] (input (47::tail))) :
    Steps c .Script args [] [token tail lead,semicolon gap] [token tail lead,semicolon gap]
      [false,false] (roles .other (parseWith args lead gap p)) := by
  rw [roles_eq]
  refine .copy (first lead tail _) (.copy ?_ .finish)
  intro h
  have hit := Restricted.necessary h.2.1
  contradiction

abbrev script (args : List Argument) (p : Parse c .RegularExpressionLiteral [] (input (47::tail))) :=
  parseWith args [] [] p

theorem script_steps (args : List Argument) (p : Parse c .RegularExpressionLiteral [] (input (47::tail))) :
    Steps c .Script args [] [⟨47::tail,false,[]⟩] [⟨47::tail,false,[]⟩,semi] [false,true]
      (roles .other (script args p)) := inserted args [] p

/-- The original full-token entry point, including the trivial initial
context when the source begins with the opening slash. -/
def fromLiteral (args : List Argument)
    (p : Parse c .RegularExpressionLiteral [] (input (47::tail)))
    (clear : TriviaAudit.fastTrivia c .initial (47::tail) = none)
    (fuel : Nat) : Option (Reading c .Script args (47::tail)) := by
  have step := (maximal (c := c) (src := tail) (part := tail) (rest := [])
    (.inl rfl) ⟨p⟩ (List.append_nil _).symm rfl).1
  have keep := TriviaAudit.fastTrivia_miss (first := true) (r := false) (t := false)
    (a := false) (b := false) clear step
  have lex : Lexed c .Script args [] true [] [(false,false)] (47::tail)
      [⟨47::tail,false,[]⟩] [false,true] :=
    .emit (inserted := false) (marks := [true]) (.inl rfl) (by simp) step keep (.eof (.inr rfl))
  exact (refineText (script args p) lex (script_steps args p) fuel).toOption

end Ecma262.Grammar.Chart.SingleExpression
