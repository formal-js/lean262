module

public import Ecma262.RegExp.Reader.Unique

@[expose] public section

namespace Ecma262.RegExp.Reader
open Grammar PatternGrammar

variable {c : Config}

/-- Search the same chart transitions, suppressing replies that cannot
be certified by firstMatch. This prevents a lower-priority tree from
taking the only slot at a shared endpoint. The result still passes the
independent structural priority check. A miss here is inconclusive. -/
def rankedFill (find : Chart.Lookup c Chart.CheckFailure) :
    Nat → Chart.State c → Except Failure (Chart.State c)
  | _, ⟨table,[]⟩ => .ok ⟨table,[]⟩
  | 0, _ => .error (.chart .exhausted)
  | fuel+1, ⟨table,.ask q k :: todo⟩ =>
      rankedFill find fuel (Chart.advance c table todo (.ask q k))
  | fuel+1, ⟨table,.reply q a :: todo⟩ =>
    match priority find q.env q.nt q.src a.rule with
    | .ok _ => rankedFill find fuel (Chart.advance c table todo (.reply q a))
    | .error .earlierAlternative => rankedFill find fuel ⟨table,todo⟩
    | .error e => .error e

def rankedParse (find : Chart.Lookup c Chart.CheckFailure) (args : List Argument)
    (ts : Stream) (fuel : Nat) : Except Failure (Parse c .Pattern args ts) := do
  let q : Chart.Query := ⟨.Pattern,bindArgs c (fun _ => false) args,ts⟩
  let chart ← rankedFill find fuel {pending := [.ask q (fun _ => [])]}
  let replies := ((chart.table.get? q).getD Chart.Bucket.empty).answers
  match Chart.firstComplete (ρ := fun _ => false) (args := args) replies with
  | .ok d => return d
  | .error _ => throw .earlierAlternative

def orderedParse (find : Chart.Lookup c Chart.CheckFailure) (args : List Argument)
    (ts : Stream) (fuel : Nat) (d : Parse c .Pattern args ts) :
    Except Failure {e : Parse c .Pattern args ts // recursivelyOrdered e} := do
  match certify find d with
  | .ok yes => return ⟨d,ordered_recursively d yes.down⟩
  | .error .earlierAlternative =>
    let other ← rankedParse find args ts fuel
    let ok ← certify find other
    return ⟨other,ordered_recursively other ok.down⟩
  | .error e => throw e

abbrev Pass (annex unicode sets named : Bool) (source : Source) :=
  accepted annex unicode sets named source

abbrev Certified (P : Node → Prop) := {tree : Node // P tree}

abbrev Answer (P : Node → Prop) :=
  {tree : Option Node // match tree with
    | none => ¬ ∃ t, P t
    | some t => P t}

def checked (annex unicode sets named : Bool) (source : Source) (count fuel : Nat)
    (d : Parse (config annex unicode named count) .Pattern (arguments unicode sets named)
      (input source)) :
    Except Failure (Certified (Pass annex unicode sets named source)) := do
  let cfg := config annex unicode named count
  let args := arguments unicode sets named
  let q : Chart.Query := ⟨.Pattern,bindArgs cfg (fun _ => false) args,input source⟩
  let find ← (Chart.cache cfg q fuel).mapError Failure.chart
  let e ← orderedParse find args (input source) fuel d
  let tree := root e.val
  if exactCount : count = countLeftCapturingParensWithin tree then
    if ok : validPattern annex tree then
      return ⟨tree,count,e.val,e.property,rfl,exactCount,ok⟩
    else throw .uncertifiedEarlyError
  else throw .countMismatch

/-- The initial tree only suggests the capture count. Parse again with
that count and check the count of the *resulting* tree before returning.
An inaccurate suggestion can never certify an ECMAScript result. -/
def tryCount (annex unicode sets named : Bool) (source : Source) (count fuel : Nat) :
    Except Failure (Certified (Pass annex unicode sets named source)) := do
  let cfg := config annex unicode named count
  match Chart.parse cfg .Pattern (arguments unicode sets named) (input source) fuel with
  | .ok d => checked annex unicode sets named source count fuel d
  | .error .noWitness => throw .missingCandidate
  | .error .exhausted => throw (.chart .exhausted)

/-- Failure to find a syntax derivation is checked against a closed
chart at the largest admissible capture count. Unlike a parse budget or
a local priority failure, this excludes all successful derivations. -/
def readPass (annex unicode sets named : Bool) (source : Source) (fuel : Nat) :
    Except Failure (Answer (Pass annex unicode sets named source)) := do
  let cfg := config annex unicode named maxCaptures
  let args := arguments unicode sets named
  match Chart.parse cfg .Pattern args (input source) fuel with
  | .error .exhausted => throw (.chart .exhausted)
  | .error .noWitness =>
    match ← (Chart.derive (Chart.lookup cfg fuel) (fun _ => false) [.call .Pattern args]
        (input source) []).mapError Failure.chart with
    | .isTrue _ => throw .missingCandidate
    | .isFalse no =>
      return ⟨none,by
        rintro ⟨_,ok⟩
        obtain ⟨d,_⟩ := accepted_wide ok
        exact no ⟨d⟩⟩
  | .ok d =>
    let count := countLeftCapturingParensWithin (root d)
    match tryCount annex unicode sets named source count fuel with
    | .ok answer => return ⟨some answer.val,answer.property⟩
    | .error e =>
      if invalid : validPattern annex (root d) = false then
        let same ← unique annex unicode sets named source fuel d
        return ⟨none,by
          rintro ⟨tree,ok⟩
          have eq := same.down tree ok
          obtain ⟨_,_,_,_,_,valid⟩ := ok
          rw [eq,invalid] at valid
          contradiction⟩
      else throw e

/-- When a second-pass rejection needs the presence of a group name in
*every* successful first parse, check the first tree for uniqueness
before transporting the presence test. -/
def forcedFirst (source : Source) (fuel : Nat)
    (ok : accepted true false false false source tree) :
    Except Failure (PLift (∀ other, accepted true false false false source other → other = tree)) := do
  match Chart.parse (config true false false maxCaptures) .Pattern
      (arguments false false false) (input source) fuel with
  | .ok d =>
    let fixed ← unique true false false false source fuel d
    return ⟨fun other valid => (fixed.down other valid).trans (fixed.down tree ok).symm⟩
  | .error .noWitness => throw .missingCandidate
  | .error .exhausted => throw (.chart .exhausted)

end Ecma262.RegExp.Reader
