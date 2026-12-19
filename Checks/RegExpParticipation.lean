import Ecma262.Runtime.RegExpParticipation

namespace Checks.RegExpParticipation
open Ecma262 Ecma262.Runtime Ecma262.Runtime.RegExpParticipation
open RegExp
open RegExpResultsAudit (Name Layout participating)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 2200

/-- Positive test cases use the checked reader and executable matcher.
Fuel exhaustion, a rejected parse, and a failed match all fail these
tests. The name column is projected from the verified layout. -/
private def observe (source flags input : JSString) (start : Nat) (annex : Bool := false) :
    Option (MatchResult × List Name × List JSString) := do
  let parsed ← (Reader.parsePattern annex source flags 200000).toOption
  match parsed with
  | ⟨none,_⟩ => none
  | ⟨some tree,valid⟩ =>
    let slots : Slots := ⟨source,flags,tree,annex⟩
    match Executable.Total.run slots input start with
    | some ⟨some result,hit⟩ =>
      let names := checked slots input start valid result hit
      return (result,names.val,participating result.captures names.val)
    | _ => none

private def x := lit "x"
private def two : List Name := [some x, some x]

-- The final successful repetition determines the entire capture interval.
#guard observe (lit "(?:(?<x>a)|(?<x>b))+") (lit "d") (lit "ab") 0 ==
  some (⟨2,[none,some ⟨1,2⟩]⟩,two,[x])
#guard observe (lit "(?:(?<x>a)|(?<x>b))+") (lit "d") (lit "ba") 0 ==
  some (⟨2,[some ⟨1,2⟩,none]⟩,two,[x])
#guard observe (lit "(?:(?<x>a)|(?<x>b)|c){2}") (lit "d") (lit "bc") 0 ==
  some (⟨2,[none,none]⟩,two,[])

-- Backwards matching reverses sequence order, not the capture numbering.
#guard observe (lit "(?<=(?<x>a)|(?<x>b))") (lit "du") (lit "b") 1 ==
  some (⟨1,[none,some ⟨0,1⟩]⟩,two,[x])

-- Annex B's second parse and escaped spelling still give one decoded name.
#guard observe (lit "(?<x>)|(?<\\u0078>)") (lit "d") (lit "") 0 true ==
  some (⟨0,[some ⟨0,0⟩,none]⟩,two,[x])

-- A positive assertion's captures survive and feed a named backreference.
#guard observe (lit "(?=(?<x>a)|(?<x>b))\\k<x>") (lit "dv") (lit "a") 0 ==
  some (⟨1,[some ⟨0,1⟩,none]⟩,two,[x])

theorem first_occurrence {slots : Slots} {input : JSString} {i j : Nat} {result : MatchResult}
    (parsed : Escape.parses slots slots.source slots.pattern)
    (hit : RegExpResultsAudit.MatchAt input slots i j result) :
    ∃ ns, RegExpResults.resultCaptureNames slots.pattern = some ns ∧
      (participating result.captures ns).Nodup ∧ Layout input slots.pattern result ns := by
  obtain ⟨_,ok⟩ := first_layout parsed hit
  exact ⟨_,ok.names,ok.valid.unique,ok⟩

end Checks.RegExpParticipation
