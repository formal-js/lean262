module

public import Ecma262.Grammar.Chart.SingleExpression.Read
public import Ecma262.Grammar.Chart.Combined
public import Ecma262.Grammar.Chart.Total.Fixed
public import Ecma262.Grammar.Chart.Refine.Total
public import Ecma262.Grammar.SupplementalFailure

@[expose] public section

namespace Ecma262.Grammar.Chart

/-- Search for a fully refined parse satisfying an arbitrary decidable
test on the restored tree. Both answers come with proofs. -/
def resolveSource (c : Config) (goal : NT) (args : List Argument)
    (syn : LexicalAudit.syntactic goal = true) (src : Source) (fastFuel := 200000) :
    Total.Resolver c goal args src :=
  Total.resolve c goal args syn src
    (Total.fromList fun raw => totalRefinements c raw fastFuel) fastFuel

/-- Decide syntactic recognition, including lexical goal selection,
automatic semicolon insertion and mandatory supplemental parses. The
budget limits only the optimizations. -/
def readAtBudget (c : Config) (goal : NT) (args : List Argument)
    (syn : LexicalAudit.syntactic goal = true) (src : Source) (fastFuel := 200000) :
    Total.Answer (ASI.RefinedText c goal args src) :=
  match SingleExpression.read c goal args src fastFuel with
  | some t => .yes t.val t.property
  | none =>
    match hit : Combined.read c goal args syn src fastFuel with
    | .ok (some t) => .yes t.val t.property
    | .ok none => .no fun _ ok => ok.derivation.excludes_failure (Combined.rejected hit)
    | .error _ => Total.unfiltered (resolveSource c goal args syn src fastFuel)

/-- Long scripts can exhaust a fixed first pass and start exploring
alternative semicolon placements despite having an ordinary parse.
This hint affects only search order. The total fallback is unchanged. -/
def totalReadSource (c : Config) (goal : NT) (args : List Argument)
    (syn : LexicalAudit.syntactic goal = true) (src : Source) (fastFuel := 200000) :
    Total.Answer (ASI.RefinedText c goal args src) :=
  let budget := if goal = .Script ∨ goal = .Module then max fastFuel (64 * src.length) else fastFuel
  readAtBudget c goal args syn src budget

def decideSource (c : Config) (goal : NT) (args : List Argument)
    (syn : LexicalAudit.syntactic goal = true) (src : Source) (fastFuel := 200000) :
    Decidable (∃ tree, ASI.RefinedText c goal args src tree) :=
  match totalReadSource c goal args syn src fastFuel with
  | .yes t ok => .isTrue ⟨t,ok⟩
  | .no bad => .isFalse fun ⟨t,ok⟩ => bad t ok

end Ecma262.Grammar.Chart
