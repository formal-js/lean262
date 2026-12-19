import Ecma262.Grammar.Chart.Combined

namespace Checks.ChartSubstitution
open Ecma262 Grammar Grammar.Chart Combined

private def source (s : String) : Source :=
  s.toList.map (fun ch => ⟨ch.val.toNat,by have := ch.valid; omega⟩)

/-- Exercise the provisional scan, including insertion probes and
the complete parse that licenses the actual substitution boundaries. -/
private def direct (s : String) (stops : List Nat := []) : Option Stream := do
  let p ← Substitution.scan {} .Script [] rfl 200000 stops 0 [] true [] (source s)
  let .ok (.yes d) := verdict {} .Script [] p.tokens 200000 | none
  let data := Substitution.certified p d
  let .ok (some _) := Combined.candidate rfl 200000 data | none
  return data.tokens

#guard !Substitution.possible (source "let s=`plain`;")
#guard Substitution.possible (source "`a${x}`;")
#guard (direct "`a${x}b${y}c`;").map (·.map Token.text) ==
  some (["`a${","x","}b${","y","}c`",";"].map source)
#guard (direct "let s=`a${({x:1}).x},b${`c${3}`}`;").isSome
#guard (direct "x=`a\\${x} ${y}`;").isSome

-- Only the marked version of the same input has a whole parse.
private def beforeBody := "f()\ng(`a${x}`);"
#guard (direct beforeBody).isNone
#guard (direct beforeBody [3]).isSome
#guard (direct beforeBody [1]).isNone
#guard (direct "`a${x + }`;").isNone

private def outcome (s : String) (fuel := 200000) : Option Bool :=
  (Combined.read {} .Script [] rfl (source s) fuel).toOption.map Option.isSome

#guard outcome beforeBody == some true
#guard outcome "f()\n`a${x}`;" == some true
#guard outcome "x=`a${x + }`;" == some false
#guard outcome "x=`a${x}`;" 0 == none

end Checks.ChartSubstitution
