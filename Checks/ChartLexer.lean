import Ecma262.Grammar.Chart.Lexer
import Ecma262.Grammar.Chart.Verify

namespace Checks.ChartLexer
open Ecma262 Ecma262.Grammar Ecma262.Grammar.Chart

variable {c : Config} {g : Goal} {src : Source} {contexts : Contexts} {budget : Nat}

/-- The only assumption about the search budget here is that the
individual chart lookups checked successfully. -/
theorem exact_tokens (checked : tokenize (lookup c budget) contexts src = .ok tokens) :
    (tokens = none ↔ ∀ ts, ¬ tokenizes c contexts src ts) ∧
    (∀ ts, tokens = some ts ↔ tokenizes c contexts src ts) :=
  ⟨rejection_iff _ _ _ checked,scan_iff _ _ _ checked⟩

theorem budget_independent
    (first : tokenize (lookup c a) contexts src = .ok xs)
    (second : tokenize (lookup c b) contexts src = .ok ys) : xs = ys := by
  apply Option.ext
  intro ts
  exact ((exact_tokens first).2 ts).trans ((exact_tokens second).2 ts).symm

theorem same_element (x y : Lexeme c g src) : x.split? = y.split? := by
  apply Option.ext
  rintro ⟨chunk,rest⟩
  exact (x.split_iff chunk rest).trans (y.split_iff chunk rest).symm

theorem exhausted (c : Config) (g : Goal) (src : Source) :
    longest (lookup c 0) g src = .error .exhausted := rfl

theorem empty (c : Config) (budget : Nat) :
    tokenize (lookup c budget) [] [] = .ok (some []) := rfl

theorem missing_goal (p : CodePoint) (c : Config) (budget : Nat) (rest : Source) :
    tokenize (lookup c budget) [] (p :: rest) = .ok none := rfl

/-- Executable regression checks of the concrete search and verifier.
Errors remain distinct from checked lexical rejection in every test. -/
private def element (g : Goal) (src : Source) (c : Config := {}) :
    Except CheckFailure (Option (Source × Source × Bool)) := do
  match ← longest (lookup c 200000) g src with
  | .none _ => return none
  | .found chunk rest _ skip => return some (chunk,rest,@decide _ skip)

private def found (g : Goal) (chunk rest : Source) (skip : Bool := false)
    (c : Config := {}) : Bool :=
  (element g (chunk ++ rest) c).toOption == some (some (chunk,rest,skip))

private def rejected (g : Goal) (src : Source) : Bool :=
  (element g src).toOption == some none

-- Slash and closing brace change their maximal match with the goal.
#guard found .regexp [47,120,47,103] []
#guard found .div [47] [120,47,103]
#guard found .regexpOrTail [125,97,36,123] [98,125,96]
#guard found .divOrTail [125,96] []
#guard found .div [125] [96]
#guard found .initial [62,62,62,61] [32]
#guard found .initial [34,0xd800,34] []
#guard rejected .initial [34,97]
#guard rejected .initial []

-- Numeric restrictions including escaped and supplementary identifier starts.
#guard found .initial [49,48,46,51,101,45,52] [43]
#guard found .initial [48,120,70,70,110] [59]
#guard rejected .initial [49,48,120]
#guard rejected .initial [49,50,51,92,117,48,48,54,49]
#guard rejected .initial [48,120,70,70,110,0x10400]
#guard rejected .initial [49,110,50]

-- Annex B comments, restriction to scripts and initial hashbang.
#guard found .initial [60,33,45,45,120] [10,120] true {annexB := true}
#guard found .initial [60] [33,45,45,120,10,120] false {annexB := true,moduleGoal := true}
#guard found .initial [35,33,120] [10,120] true
#guard rejected .div [35,33,120,10,120]
#guard found .initial [47,47,120] [10] true

private def tokens (goals : Contexts) (src : Source) : Option (Option Stream) :=
  (tokenize (lookup {} 200000) goals src).toOption

-- A multiline comment and whitespace are retained exactly on the next
-- token. Trailing whitespace produces no extra token.
#guard tokens (List.replicate 5 (false,false)) [97,47,42,13,10,42,47,32,98,32] ==
  some (some [⟨[97],false,[]⟩,⟨[98],true,[47,42,13,10,42,47,32]⟩])
#guard tokens (List.replicate 3 (false,false)) [35,33,120,10,97] ==
  some (some [⟨[97],true,[35,33,120,10]⟩])
#guard tokens (List.replicate 2 (false,false)) [97,32,98] == some none
#guard tokens (List.replicate 2 (false,false)) [97] == some none
#guard tokens [(false,false)] [49,120] == some none

end Checks.ChartLexer
