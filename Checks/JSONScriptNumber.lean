import Ecma262.Grammar.JSONScript.Number

namespace Checks.JSONScriptNumber
open Ecma262 Ecma262.Grammar Ecma262.Grammar.JSONScript Ecma262.Runtime Ecma262.NumericText

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

theorem exponent_token (c : Config) :
    lexical c .NumericLiteral [49,46,50,101,43,51,44,49] [44,49] ∧
    ∀ rest, lexical c .NumericLiteral [49,46,50,101,43,51,44,49] rest → 2 ≤ rest.length := by
  have valid : JSONText.NumberSyntax [49,46,50,101,43,51] :=
    (JSONText.number_exact _).mp rfl
  cases valid with
  | positive form => exact (number_token_config c [49,46,50,101,43,51] form [44,49]
      ⟨44,[49],rfl,by decide⟩).2

def atom (text : Source) : Token := ⟨text,false,[]⟩

theorem minus_zero (c : Config) (choice : Choice) :
    ∃ p : Parse c .NumericLiteral [] (input [48]), ∃ x : Number,
      literalValue choice false (.token .NumericLiteral (atom [48]) [root p]) =
        some (.number x) ∧ x.unaryMinus = Number.negZero :=
  negative_literal c choice (atom [48]) (lit "-0") (.negative (.zero (.whole .absent))) rfl rfl

theorem minus_underflow (c : Config) (choice : Choice) :
    ∃ p : Parse c .NumericLiteral [] (input [49,101,45,52,48,48]), ∃ x : Number,
      literalValue choice false (.token .NumericLiteral (atom [49,101,45,52,48,48]) [root p]) =
        some (.number x) ∧ x.unaryMinus = Number.negZero :=
  negative_literal c choice (atom [49,101,45,52,48,48]) (lit "-1e-400")
    ((JSONText.number_exact _).mp rfl) rfl rfl

theorem plus_overflow (c : Config) (choice : Choice) :
    ∃ p : Parse c .NumericLiteral [] (input [49,69,43,51,48,57]),
      literalValue choice false (.token .NumericLiteral (atom [49,69,43,51,48,57]) [root p]) =
        some (.number (.inf false)) := by
  have valid : JSONText.NumberSyntax [49,69,43,51,48,57] :=
    (JSONText.number_exact _).mp rfl
  cases valid with
  | positive form =>
    exact positive_literal c choice (atom [49,69,43,51,48,57]) (lit "1E+309")
      (.positive form) rfl rfl (number_token_config c [49,69,43,51,48,57] form [41,59]
        ⟨41,[59],rfl,by decide⟩).1

/-- Truncating to 20 significant digits falls just short of the binary
midpoint at 1 + 2⁻⁵³. Incrementing the last retained digit crosses it. -/
def long := lit "-1.00000000000000011102"
def digits : Source := (long.val.drop 1).map UTF16.single
def next := Number.finite true ⟨1023 * 2^52 + 1,by decide⟩

theorem long_choices (c : Config) (up : Bool) :
    ∃ p : Parse c .NumericLiteral [] (input digits), ∃ x : Number,
      literalValue (fun _ _ => up) false (.token .NumericLiteral (atom digits) [root p]) =
        some (.number x) ∧ x.unaryMinus = if up then next else Number.one.unaryMinus := by
  apply negative_literal c (fun _ _ => up) (atom digits) long ((JSONText.number_exact _).mp rfl)
  · cases up <;> decide +kernel
  · rfl

end Checks.JSONScriptNumber
