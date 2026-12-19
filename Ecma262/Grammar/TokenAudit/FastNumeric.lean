module

public import Ecma262.Grammar.TokenAudit.FastNumeric.Language
public import Ecma262.Grammar.Chart.SingleExpression.Lexeme

@[expose] public section

namespace Ecma262.Grammar.TokenAudit.FastNumeric
open JSONScript.Numeric Chart

def followers := [NT.IdentifierStart,.IdentifierStartChar,.UnicodeIDStart,.DecimalDigit]

theorem found {p q : CodePoint} {src chunk rest : Source}
    (digit : p ∈ digits) (split : src = chunk ++ q :: rest)
    (barrier : allowed q.val = false) (stop : ParseFailure.Closed c followers q)
    (read : lexical c .NumericLiteral (p::chunk) []) :
    Longest c g (p::src) (p::chunk) (q::rest) := by
  subst src
  refine ⟨rfl,by simp,(only digit).mpr (extend read _),?_,?_⟩
  · exact fun other yes => maximal (p::chunk) barrier other ((only digit).mp yes)
  · intro _ endPos
    exact ⟨ParseFailure.Closed.noLexical stop (by decide),ParseFailure.Closed.noLexical stop (by decide)⟩

/-- Submit the entire candidate to the grammar. The alphabet is only a
bound on its extent. An overestimate, an invalid follower, or a search
failure always leaves the full input available to the ordinary lexer. -/
def scan (find : Lookup c ε) (g : Goal) : (src : Source) → Option (Lexeme c g src)
  | [] => none
  | p :: tail => do
    if digit : p ∈ digits then
      let f := fun x : CodePoint => allowed x.val
      let chunk := tail.takeWhile f
      match e : tail.dropWhile f with
      | [] => none
      | q :: rest =>
        if ok : allowed q.val = false ∧ ParseFailure.Closed c followers q then
          let .ok (.isTrue read) := lexicalAt find .NumericLiteral (p::chunk) [] | none
          have split : tail = chunk ++ q :: rest := by
            rw [← e]; exact (List.takeWhile_append_dropWhile ..).symm
          some (.found (p::chunk) (q::rest) (found digit split ok.1 ok.2 read)
            (.isFalse (keep digit)))
        else none
    else none

def orChart (find : Lookup c ε) (g : Goal) (src : Source) : Except ε (Lexeme c g src) :=
  match scan find g src with
  | some hit => .ok hit
  | none => SingleExpression.orChart find g src

theorem preserves {find : Lookup c ε} {answer : Lexeme c g src}
    (old : SingleExpression.orChart find g src = .ok answer) :
    orChart find g src = .ok answer := by
  unfold orChart
  split
  · exact congrArg Except.ok (SingleExpression.unique_lexeme _ _)
  · exact old

end Ecma262.Grammar.TokenAudit.FastNumeric
