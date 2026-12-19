import Ecma262.Grammar.Chart.Reject.Changed
import Ecma262.Grammar.Chart.Prefix

namespace Checks.ChartReject
open Ecma262 Ecma262.Grammar Ecma262.Grammar.Chart Ecma262.Grammar.ASI

variable {c : Config} {goal : NT} {args : List Argument} {before : Stream}
  {ε : Type} {t : Token}

theorem certified (syn : LexicalAudit.syntactic goal = true)
    (tests : PrefixTests c goal args ε)
    (special : LexicalAudit.boundary (t.text.map Fin.val) = true)
    (done : rejectOracle syn tests before t = .ok none) (suffix : Stream) :
    allowed c goal args before t suffix :=
  (Reject.exact syn tests special done).2.mp rfl suffix

theorem one_witness_blocks (oracle : RejectOracle c goal args ε)
    (hit : allowed c goal args before t suffix) :
    ∀ proof, oracle before t ≠ .ok (some proof) := by
  intro proof eq
  have := Reject.prevents oracle hit eq
  contradiction

theorem failure (syn : LexicalAudit.syntactic goal = true)
    (tests : PrefixTests c goal args ε)
    (miss : tests.allowed before t [] = .error e)
    (special : LexicalAudit.boundary (t.text.map Fin.val) = true) :
    rejectOracle syn tests before t = .error e :=
  (Reject.failure_iff syn tests special e).mpr miss

private def reject := rejectOracle (by decide) (tests {} .Script [] 200000)

private def outcome (before : Stream) (old : Source) :
    Option Bool :=
  (reject before ⟨old,true,[10]⟩).toOption.map Option.isSome

-- Slash and division-assignment cannot follow the initial empty prefix.
-- After an identifier both are legal, even with a line terminator.
#guard outcome [] [47] == some true
#guard outcome [] [47,61] == some true
#guard outcome (input [97]) [47] == some false
#guard outcome (input [97]) [47,61] == some false
#guard outcome [] [47,114,47] == some false
#guard outcome (input [97]) [47,114,47] == some true
#guard outcome [] [125] == some true
#guard outcome (input [123]) [125] == some false

private def script : ContextOracle {} .Script [] CheckFailure :=
  fun before first => selectGoal (by decide) before first
    (fun t test => ask {} .Script [] before t [] none test 200000)

private def switched (src : Source) :
    Option (Option (Stream × Stream × List Bool)) :=
  (lexContextual (lookup {} 200000) script src [false,true,true] reject).toOption.map
    fun answer => answer.map fun ok => (ok.original,ok.tokens,ok.marks)

private def keyword : Token := ⟨[100,101,98,117,103,103,101,114],false,[]⟩
private def regexp : Token := ⟨[47,120,47],true,[10]⟩

-- Inserting a semicolon after debugger can change / into /x/.
-- The same change after a is blocked by the original valid division.
#guard switched (keyword.text ++ [10] ++ regexp.text) ==
  some (some ([keyword,regexp],[keyword,semi,regexp,semi],[false,true,false,true]))
#guard switched ([97,10] ++ regexp.text) == some none

end Checks.ChartReject
