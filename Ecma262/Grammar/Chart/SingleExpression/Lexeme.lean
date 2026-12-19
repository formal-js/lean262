module

public import Ecma262.Grammar.Chart.SingleExpression.Longest
public import Ecma262.Grammar.Chart.SingleExpression.Lexer
public import Ecma262.Grammar.Chart.Lexer.Longest

@[expose] public section

namespace Ecma262.Grammar.Chart.SingleExpression

/-- Produce a lexical answer only for a complete RegularExpressionLiteral
at the current position, under a goal that permits it. Keep the original
suffix for the subsequent scan. The pattern grammar, semantic errors and
syntactic context are checked separately by their existing algorithms. -/
def lexeme (c : Config) (g : Goal) : (src : Source) → Option (Lexeme c g src)
  | [] => none
  | p :: src => do
    if slash : p = 47 then
      if good : g = .initial ∨ g = .regexp ∨ g = .regexpOrTail then
        let lit ← Lexer.scan c src
        have yes := maximal good lit.lexical (part := lit.chunk)
          (congrArg (List.cons 47) lit.split) lit.boundary
        slash.symm ▸ some (.found (47::lit.chunk) lit.rest yes.1 (.isFalse yes.2))
      else none
    else none

/-- Longest-match uniqueness fixes both text and suffix. The trivia
decision cannot differ on the same input and suffix. In particular
a rejection from a complete ordinary chart can never become a token. -/
theorem unique_lexeme (a b : Lexeme c g src) : a = b := by
  cases a with
  | none no =>
    cases b with
    | none => rfl
    | found _ _ step _ => exact (no _ _ step).elim
  | found _ _ first da =>
    cases b with
    | none no => exact (no _ _ first).elim
    | found _ _ second db =>
      obtain ⟨rfl,rfl⟩ := first.unique second
      cases Subsingleton.elim da db
      rfl

/-- An unsupported goal, a non-slash input, or a malformed literal asks
the original chart exactly as before. -/
def orChart (find : Lookup c ε) (g : Goal) (src : Source) :
    Except ε (Lexeme c g src) :=
  match lexeme c g src with
  | some hit => .ok hit
  | none => Chart.longest find g src

theorem preserves {find : Lookup c ε} {answer : Lexeme c g src}
    (old : Chart.longest find g src = .ok answer) : orChart find g src = .ok answer := by
  unfold orChart
  split
  · exact congrArg Except.ok (unique_lexeme _ _)
  · exact old

end Ecma262.Grammar.Chart.SingleExpression
