import Ecma262.Grammar.Chart.Body

namespace Checks.ChartBody
open Ecma262 Ecma262.Grammar Ecma262.Grammar.Chart

variable {c : Config} {ρ : Env} {ts rest : Stream} {body : List Atom}
  {ε : Type} {find : Lookup c ε}

theorem exact_endpoint (rows : Body.Ends c ρ body ts)
    (_ok : deriveAll find ρ body ts = .ok rows) (rest : Stream) :
    rest ∈ rows.val ↔ Derives c ρ body ts rest := rows.property rest

theorem independent (x y : Body.Ends c ρ body ts) (rest : Stream) :
    rest ∈ x.val ↔ rest ∈ y.val :=
  (x.property rest).trans (y.property rest).symm

theorem split (xs ys : List Atom) (left : Body.Ends c ρ xs ts)
    (all : Body.Ends c ρ (xs ++ ys) ts) (rest : Stream) :
    rest ∈ all.val ↔ ∃ mid ∈ left.val, Derives c ρ ys mid rest := by
  simp only [all.property,Body.append_iff,left.property]

theorem endpoints_are_suffixes (rows : Body.Ends c ρ body ts) (mem : rest ∈ rows.val) :
    rest = ts.drop (ts.length - rest.length) := by
  obtain ⟨part,rfl⟩ := Body.suffix rows mem
  simp

theorem queries_required (c : Config) (nt : NT) (args : List Argument) (ρ : Env)
    (ts rest : Stream) :
    derive (lookup c 0) ρ [.call nt args] ts rest = .error .exhausted := rfl

/-- Concrete regression tests use complete checked charts. An exhausted or
incomplete chart fails the test even when the expected endpoint set is empty. -/
private def positions (body : List Atom) (ts : Stream) (ρ : Env := fun _ => false) :
    Option (List Nat) := do
  let result ← (deriveAll (lookup {} 200000) ρ body ts).toOption
  return (result.val.map List.length).mergeSort

private def accepted (body : List Atom) (ts rest : Stream) : Option Bool := do
  let answer ← (derive (lookup {} 200000) (fun _ => false) body ts rest).toOption
  return @decide _ answer

-- Arbitrary prefixes of left-recursive and mutually recursive productions.
#guard positions [.call .IdentifierName []] (input [97,98,99,43,100]) == some [2,3,4]
#guard positions [.call .NumericLiteral []] (input [49,50,51,46,52,53,101,55]) ==
  some [0,2,3,4,5,6,7]
#guard positions [.call .Expression [.on .In]] (input [97,43,98,43,99,59]) == some [1,3,5]
#guard accepted [.call .Expression [.on .In],.word [59]] (input [97,43,98,43,99,59]) [] == some true

-- A passed parameter changes whether the relational operator is legal.
private def rel : Stream := [⟨[97],false,[]⟩,⟨[105,110],false,[32]⟩,⟨[98],false,[32]⟩]
#guard positions [.call .Expression [.pass .In]] rel == some [2]
#guard positions [.call .Expression [.pass .In]] rel (fun p => decide (p = .In)) == some [0,2]

-- A lexical subparse inside a token has to consume every code point.
private def arrow : List Atom := [.token .IdentifierName [],.noLT,.word [61,62]]
#guard positions arrow [⟨[97,98],false,[]⟩,⟨[61,62],false,[32]⟩] == some [0]
#guard positions arrow [⟨[97,98],false,[]⟩,⟨[61,62],true,[10]⟩] == some []
#guard positions arrow [⟨[97,43],false,[]⟩,⟨[61,62],false,[]⟩] == some []
#guard accepted [.word [97]] rel [⟨[105,110],false,[]⟩,⟨[98],false,[32]⟩] == some false
#guard accepted [.word [97]] rel rel.tail == some true

-- Characters are single-code-point tokens with no raw trivia. A `chars`
-- atom also requires the exact raw-token structure, including for length zero.
#guard positions [.char .lead,.char .trail,.chars []] (input [0xd800,0xdc00]) == some [0]
#guard positions [.char .any] [⟨[97],false,[32]⟩] == some []
#guard positions [.chars [97,98]] (input [97,98,99]) == some [1]
#guard positions [.chars [97,98]] [⟨[97,98],false,[]⟩,⟨[],false,[]⟩] == some []
#guard positions [.chars [1114112]] (input [0]) == some []

-- Optional symbols may be nested. Lookahead does not consume input.
#guard positions [.opt (.opt (.word [97])),.opt (.word [97])] (input [97,97]) == some [0,1,2]
#guard positions [.look true [[.word [[97]],.noLT,.word [[98]]]],.char .any] (input [97,98]) ==
  some [1]
#guard positions [.look false [[.word [[97]]]]] (input [97,98]) == some []
#guard positions [.opt .noLT,.opt (.chars [])] [] == some [0]

end Checks.ChartBody
