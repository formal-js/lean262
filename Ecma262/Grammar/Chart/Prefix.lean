module

public import Ecma262.Grammar.Chart.Prefix.Shared
public import Ecma262.Grammar.Chart.Prefix.Observed
public import Ecma262.Grammar.Chart.Prefix.Await
public import Ecma262.Grammar.Chart.Prefix.Ending
public import Ecma262.Grammar.Chart.Prefix.Terminator
public import Ecma262.Grammar.Chart.Prefix.Decisions
public import Ecma262.Grammar.Chart.Insertion
public import Ecma262.Grammar.Chart.GoalSelection
public import Ecma262.Grammar.Chart.Verify

@[expose] public section

namespace Ecma262.Grammar.Chart

/-- Share a checked chart across all the subqueries of a prefix search.
A row missing from this particular chart still requires a fresh check. -/
def cache (c : Config) (q : Query) (fuel : Nat) :
    Except CheckFailure (Lookup c CheckFailure) := do
  let .ok chart := fill c fuel {pending := [.ask q (fun _ => [])]}
    | throw .exhausted
  if ok : Verify.closed chart.table then
    return fun key => match found : chart.table.get? key with
      | none => lookup c fuel key
      | some b => .ok ⟨b.answers,Verify.covers ok key b found⟩
  else throw .incomplete

def ask (c : Config) (goal : NT) (args : List Argument) (before : Stream)
    (t : Token) (rest : Stream) (want : Option Bool) (test : Prefix.Filter) (fuel : Nat) :
    Except CheckFailure (Decidable (Prefix.Reached c t rest test
      ⟨fun _ => false,.other,[.call goal args],before,want⟩)) := do
  let src := before ++ t :: rest
  let find ← cache c ⟨goal,bindArgs c (fun _ => false) args,src⟩ fuel
  Prefix.sharedQuery find .exhausted fuel t rest test _ src rfl

def tests (c : Config) (goal : NT) (args : List Argument) (fuel : Nat) :
    PrefixTests c goal args CheckFailure where
  allowed before t rest := do
    let answer ← ask c goal args before t rest none (fun _ _ => true) fuel
    return @decidable_of_iff _ _ (by
      simp [Prefix.Reached,Prefix.permitsGap,ASI.allowed,ASI.atToken]) answer
  preserves before t := do
    if active : LexicalDeterminism.across before t then
      let x := Prefix.cursor goal args before
      let find ← cache c ⟨goal,bindArgs c (fun _ => false) args,before ++ [t]⟩ fuel
      let search := Prefix.expandWith t find ASI.semi [] Prefix.insertable
      let answer ← Graph.decidePath search .exhausted x fuel
      return @decidable_of_iff _ _ (Prefix.preserved_iff _ _ _ _ _ active) answer
    else return .isTrue (fun h => (active h).elim)
  restricted before t rest := do
    if h : t.text.head? = some 125 then
      return .isFalse (Prefix.Terminator.no_restriction h)
    if bad : ¬ Prefix.Ending.possible before then
      return .isFalse (fun hit => bad (Prefix.Ending.necessary hit))
    if no : ¬ Prefix.Await.possible before t then
      return .isFalse (fun hit => no (Prefix.Await.necessary hit))
    let answer ← ask c goal args before t rest (some true) (fun _ _ => true) fuel
    return @decidable_of_iff _ _ (by
      simp [Prefix.Reached,Prefix.permitsGap,ASI.restrictedToken,ASI.atToken]) answer
  atSemi before rest role := do
    let answer ← ask c goal args before ASI.semi rest (some false)
      (fun r kind => r == role && kind == none) fuel
    return @decidable_of_iff _ _ (by
      simp [Prefix.Reached,Prefix.permitsGap,ASI.atToken,and_assoc]) answer
  whole ts := derive (lookup c fuel) (fun _ => false) [.call goal args] ts []

end Ecma262.Grammar.Chart
