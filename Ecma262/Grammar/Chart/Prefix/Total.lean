module

public import Ecma262.Grammar.Chart.Prefix.Observed
public import Ecma262.Grammar.Chart.Prefix.Await
public import Ecma262.Grammar.Chart.Prefix.Ending
public import Ecma262.Grammar.Chart.Prefix.Terminator
public import Ecma262.Grammar.Chart.Prefix.Total.Cover
public import Ecma262.Grammar.Chart.LexicalTotal

@[expose] public section

namespace Ecma262.Grammar.Chart

/-- Decide reachability for any point, including grammars with left
recursion and points whose initial body is not a production. -/
def Prefix.totalQuery {c : Config} (find : Lookup c Empty) (t : Token) (rest : Stream)
    (test : Filter) (x : Point) : Except Empty (Decidable (Reached c t rest test x)) :=
  .ok (@decidable_of_iff _ _ path_iff
    (Graph.decideCovered (expand find t rest test) x (Cover.covered c t rest x)))

/-- The ordinary verified chart is shared across point expansions.
The budget only controls that cache and its fast lookups. The graph
itself is explored to a witness or to exhaustion of its worklist. -/
def totalAsk (c : Config) (goal : NT) (args : List Argument) (before : Stream)
    (t : Token) (rest : Stream) (want : Option Bool) (test : Prefix.Filter)
    (fastFuel : Nat := 200000) :
    Except Empty (Decidable (Prefix.Reached c t rest test
      ⟨fun _ => false,.other,[.call goal args],before,want⟩)) :=
  let shared := totalCache c ⟨goal,bindArgs c (fun _ => false) args,before ++ t :: rest⟩ fastFuel
  Prefix.totalQuery shared.find t rest test _

def totalTests (c : Config) (goal : NT) (args : List Argument) (fastFuel : Nat := 200000) :
    PrefixTests c goal args Empty where
  allowed before t rest := do
    let answer ← totalAsk c goal args before t rest none (fun _ _ => true) fastFuel
    return @decidable_of_iff _ _ (by
      simp [Prefix.Reached,Prefix.permitsGap,ASI.allowed,ASI.atToken]) answer
  preserves before t := do
    if active : LexicalDeterminism.across before t then
      let x := Prefix.cursor goal args before
      let shared := totalCache c ⟨goal,bindArgs c (fun _ => false) args,before ++ [t]⟩ fastFuel
      let search := Prefix.expandWith t shared.find ASI.semi [] Prefix.insertable
      let answer := Graph.decideCovered search x (Prefix.Cover.covered c t [] x)
      return @decidable_of_iff _ _ (Prefix.preserved_iff _ _ _ _ _ active) answer
    else return .isTrue (fun h => (active h).elim)
  restricted before t rest := do
    if h : t.text.head? = some 125 then
      return .isFalse (Prefix.Terminator.no_restriction h)
    if bad : ¬ Prefix.Ending.possible before then
      return .isFalse (fun hit => bad (Prefix.Ending.necessary hit))
    if no : ¬ Prefix.Await.possible before t then
      return .isFalse (fun hit => no (Prefix.Await.necessary hit))
    let answer ← totalAsk c goal args before t rest (some true) (fun _ _ => true) fastFuel
    return @decidable_of_iff _ _ (by
      simp [Prefix.Reached,Prefix.permitsGap,ASI.restrictedToken,ASI.atToken]) answer
  atSemi before rest role := do
    let answer ← totalAsk c goal args before ASI.semi rest (some false)
      (fun r kind => r == role && kind == none) fastFuel
    return @decidable_of_iff _ _ (by
      simp [Prefix.Reached,Prefix.permitsGap,ASI.atToken,and_assoc]) answer
  whole ts := derive (totalLookup c fastFuel) (fun _ => false) [.call goal args] ts []

/-- All successful bounded queries give the same decision as the total
one, even if their charts or their derivation witnesses differ. -/
theorem totalAsk_of_ask {c goal args before t rest want test fuel answer}
    (ok : ask c goal args before t rest want test fuel = .ok answer)
    (fastFuel : Nat := 200000) :
    totalAsk c goal args before t rest want test fastFuel = .ok answer := by
  have agree : ∀ {p : Prop} (bounded : Except CheckFailure (Decidable p))
      (total : Except Empty (Decidable p)) (d : Decidable p),
      bounded = .ok d → total = .ok d := by
    intro p bounded total d _
    cases total with
    | error absent => nomatch absent
    | ok result => exact congrArg Except.ok (Subsingleton.elim result d)
  exact agree _ _ _ ok

end Ecma262.Grammar.Chart
