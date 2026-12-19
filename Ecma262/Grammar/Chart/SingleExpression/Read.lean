module

public import Ecma262.Grammar.Chart.SingleExpression.Recognize

@[expose] public section

namespace Ecma262.Grammar.Chart.SingleExpression

/-- Recognize a complete expression Script consisting of one regular
expression literal and, optionally, its written semicolon. The scanner
keeps leading trivia on each token. Every miss is inconclusive. -/
def read (c : Config) (goal : NT) (args : List Argument) (src : Source)
    (fuel : Nat) : Option (Reading c goal args src) :=
  match goal with
  | .Script =>
    let leading := skip c true src
    match start : leading.rest with
    | [] => none
    | ch :: rest => do
      if eq : ch = 47 then
        let lit ← Lexer.scan c rest
        recognized args leading (by rw [start,eq]) lit fuel
      else none
  | _ => none

theorem only_script {hit : Reading c goal args src} (found : read c goal args src fuel = some hit) :
    goal = .Script := by
  unfold read at found
  split at found
  · rfl
  · contradiction

end Ecma262.Grammar.Chart.SingleExpression
