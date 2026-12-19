module

public import Ecma262.Grammar.Chart.DoWhile
public import Ecma262.Grammar.Chart.Reject
public import Ecma262.Grammar.Chart.Contextual.Fast
public import Ecma262.Grammar.Chart.Prefix
public import Ecma262.Grammar.Chart.Refine

@[expose] public section

namespace Ecma262.Grammar.Chart

abbrev Reading (c : Config) (goal : NT) (args : List Argument) (src : Source) :=
  {tree : Node // ASI.RefinedText c goal args src tree}

def contexts (c : Config) (goal : NT) (args : List Argument)
    (syn : LexicalAudit.syntactic goal = true) (fuel : Nat) :
    ContextOracle c goal args CheckFailure :=
  fun before first => selectGoal syn before first fun t test =>
    ask c goal args before t [] none test fuel

def selectContext (c : Config) (goal : NT) (args : List Argument)
    (syn : LexicalAudit.syntactic goal = true) (fuel : Nat) :
    StableGoal.Oracle c goal args CheckFailure :=
  fun before first src => selectAt syn before first src fun t test =>
    ask c goal args before t [] none test fuel

def candidate (c : Config) (goal : NT) (args : List Argument) (src : Source)
    (fuel : Nat) (data : FastContextual c goal args src) :
    Except CheckFailure (Option (Reading c goal args src)) := do
  match parse c goal args data.tokens fuel with
  | .error .exhausted => throw .exhausted
  | .error .noWitness => return none
  | .ok d =>
    match ← insertions (tests c goal args fuel) data.original data.marks d with
    | .isFalse _ => return none
    | .isTrue steps =>
      match refineTree c (root d) fuel with
      | .error .exhausted => throw .exhausted
      | .error .noWitness => return none
      | .ok ⟨tree,refined⟩ => return some ⟨ASI.restoreSpans data.marks tree,by
        obtain ⟨_,lex⟩ := data.lexed
        exact .parsed lex d steps refined⟩

/-- A successful read certifies lexical context, maximal munch, insertion
rules and supplemental parses. A search miss makes no claim of ill-formedness.
The caller must still run the syntax-directed early-error rules. -/
def readSource (c : Config) (goal : NT) (args : List Argument)
    (syn : LexicalAudit.syntactic goal = true) (src : Source) (fuel : Nat)
    (strategy : InsertionStrategy := .guided) :
    Except CheckFailure (Option (Reading c goal args src)) :=
  searchContextualFast (lookup c fuel) (selectContext c goal args syn fuel) src
    (candidate c goal args src fuel) strategy (rejectOracle syn (tests c goal args fuel))

def readScript (c : Config) (src : Source) (fuel : Nat) :=
  readSource c .Script [] (by decide) src fuel

end Ecma262.Grammar.Chart
