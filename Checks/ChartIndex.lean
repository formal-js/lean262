import Ecma262.Grammar.Chart.Verify

namespace Checks.ChartIndex
open Ecma262 Grammar Grammar.Chart

private def key (p : CodePoint) (line : Bool := false) (trivia : Source := []) : Query :=
  ⟨.IdentifierName,fun _ => false,[⟨[97,98,99,100,101,102,103,104,105,106,107,108,p],line,trivia⟩]⟩

/-- Four different one-token inputs have exactly the same index hint. -/
private def ids := [key 97,key 98,key 97 true [10],key 97 false [32]]

#guard ids.all (fun q => hash q == hash (key 97))
#guard ids.Pairwise (· ≠ ·)

/-- Check the actual dependent table, including misses for suffixes
that differ only in the trivia before a token. -/
private def lookup : Bool :=
  let t : Verify.Table {} := {}
  let t := t.insert (key 97) Bucket.empty
  let t := t.insert (key 98) Bucket.empty
  (t.get? (key 97)).isSome && (t.get? (key 98)).isSome &&
    (t.get? (key 97 true [10])).isNone && (t.get? (key 97 false [32])).isNone

#guard lookup

/-- A real left-recursive nonterminal has several distinct endpoints.
Every stored end must correspond to an actual derivation. -/
private def endpoints : Bool := Id.run do
  let q := key 97
  let q := {q with src := input [97,98,99,100,101]}
  let .ok state := fill {} 20000 {pending := [.ask q (fun _ => [])]} | return false
  let some b := state.table.get? q | return false
  return b.answers.length == 5 && b.sizes.size == 5 &&
    [1,2,3,4,5].all b.sizes.contains && !b.sizes.contains 0

#guard endpoints

end Checks.ChartIndex
