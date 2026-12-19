module

public import Ecma262.RegExp.CharSet.Case

@[expose] public section

namespace Ecma262.RegExp

structure Record (m : Mode) where
  ignoreCase : Bool := false
  multiline : Bool := false
  dotAll : Bool := false
  capturingGroupsCount : Nat := 0
  deriving DecidableEq

inductive Direction where
  | forward | backward
  deriving DecidableEq, Repr

structure CaptureRange (n : Nat) where
  start : Nat
  stop : Nat
  ordered : start ≤ stop
  bounded : stop ≤ n
  deriving DecidableEq

/-- Input is shared by every state in one match. Its length is the
index bound. List position zero holds capture number one. -/
structure MatchState (n : Nat) where
  index : Nat
  bounded : index ≤ n
  captures : List (Option (CaptureRange n))
  deriving DecidableEq

def Direction.advances (d : Direction) (i j : Nat) : Prop :=
  match d with
  | .forward => i ≤ j
  | .backward => j ≤ i

theorem Direction.refl (d : Direction) (i : Nat) : d.advances i i := by
  cases d <;> exact Nat.le_refl _

theorem Direction.trans {d : Direction} (h : d.advances i j) (k : d.advances j l) :
    d.advances i l := by
  cases d
  · exact Nat.le_trans h k
  · exact Nat.le_trans k h

def Direction.remaining (d : Direction) (n i : Nat) :=
  match d with | .forward => n - i | .backward => i

theorem Direction.decreases {d : Direction} {i j lo n : Nat}
    (bounded : j ≤ n) (adv : d.advances i j) (step : ¬ (lo = 0 ∧ j = i)) :
    lo - 1 + d.remaining n j < lo + d.remaining n i := by
  cases d <;> simp only [advances,remaining] at * <;> omega

/-- Only the outer none is ordinary match failure. Accessing a
nonexistent capture has no defined result and cannot trigger backtracking. -/
inductive MatcherAssertion where
  | captureIndex

abbrev MatcherResult (n : Nat) := Option (Except MatcherAssertion (MatchState n))

abbrev Continuation (d : Direction) (x : MatchState n) :=
  (y : MatchState n) → d.advances x.index y.index → MatcherResult n

/-- The continuation's proof argument captures the invariant that ordinary
consumption never reverses direction. Lookaround has its own continuation. -/
abbrev Matcher (m : Mode) (d : Direction) :=
  (input : List m.Character) → (x : MatchState input.length) →
    Continuation d x → MatcherResult input.length

variable {m : Mode} {d : Direction}

def emptyMatcher : Matcher m d := fun _ x k => k x (d.refl _)

def matchTwoAlternatives (left right : Matcher m d) : Matcher m d := fun input x k =>
  left input x k <|> right input x k

def thenMatch (first second : Matcher m d) : Matcher m d := fun input x k =>
  first input x fun y xy => second input y fun z yz => k z (Direction.trans xy yz)

def matchSequence (first second : Matcher m d) : Matcher m d :=
  match d with
  | .forward => thenMatch first second
  | .backward => thenMatch second first

def capture (groupIndex : Nat) (body : Matcher m d) : Matcher m d := fun input x k =>
  body input x fun y h =>
    let range : CaptureRange input.length :=
      ⟨min x.index y.index, max x.index y.index, by omega, by have := x.bounded; have := y.bounded; omega⟩
    if groupIndex < y.captures.length then
      k {y with captures := y.captures.set groupIndex (some range)} h
    else some (.error .captureIndex)

def clearCaptures (x : MatchState n) (base count : Nat) : MatchState n :=
  {x with captures := x.captures.zipIdx.map fun (r,i) =>
    if base ≤ i ∧ i < base + count then none else r}

structure Quantifier where
  minimum : Nat
  maximum : Option Nat
  greedy : Bool
  deriving DecidableEq, Repr

/-- No cut-off for unbounded quantifiers. A required repetition decreases
the lower bound. An optional repetition must advance through the input. -/
def repeatMatcher (body : Matcher m d) (base count : Nat) (greedy : Bool)
    (input : List m.Character) (lo : Nat) (hi : Option Nat) (x : MatchState input.length)
    (k : Continuation d x) : MatcherResult input.length :=
  if hi == some 0 then k x (d.refl _)
  else
    let more := fun (_ : Unit) => body input (clearCaptures x base count) fun y h =>
      if stop : lo = 0 ∧ y.index = x.index then none
      else
        have advance : d.advances x.index y.index := h
        repeatMatcher body base count greedy input (lo-1) (hi.map (· - 1)) y
          (fun z yz => k z (Direction.trans advance yz))
    if lo != 0 then more ()
    else if greedy then more () <|> k x (d.refl _)
    else k x (d.refl _) <|> more ()
termination_by lo + d.remaining input.length x.index
decreasing_by exact Direction.decreases y.bounded advance stop

def quantified (body : Matcher m d) (q : Quantifier) (base count : Nat) : Matcher m d :=
  fun input => repeatMatcher body base count q.greedy input q.minimum q.maximum

def runMatcher (matcher : Matcher m d) (input : List m.Character)
    (x : MatchState input.length) := matcher input x (fun y _ => some (.ok y))

def compilePattern (record : Record m) (body : Matcher m .forward) (input : List m.Character)
    (index : Nat) (ok : index ≤ input.length) : MatcherResult input.length :=
  runMatcher body input ⟨index,ok,List.replicate record.capturingGroupsCount none⟩

def lookaround (test : Matcher m dir) (positive : Bool) : Matcher m d := fun input x k =>
  match runMatcher test input x with
  | some (.error err) => some (.error err)
  | some (.ok y) => if positive then k {x with captures := y.captures} (d.refl _) else none
  | none => if positive then none else k x (d.refl _)

def assertion (test : List m.Character → Nat → Bool) : Matcher m d :=
  fun input x k => if test input x.index then k x (d.refl _) else none

def isLineTerminator (c : m.Character) : Bool :=
  c.val == 10 || c.val == 13 || c.val == 8232 || c.val == 8233

def beginAssertion (record : Record m) : Matcher m d := assertion fun input i =>
  i == 0 || (record.multiline && input[i-1]?.any (isLineTerminator (m := m)))

def endAssertion (record : Record m) : Matcher m d := assertion fun input i =>
  i == input.length || (record.multiline && input[i]?.any (isLineTerminator (m := m)))

def boundaryAssertion (record : Record m) (positive : Bool) : Matcher m d :=
  assertion fun input i =>
    let atIndex := isWordChar m record.ignoreCase input
    (atIndex (Int.ofNat i - 1) != atIndex i) == positive

/-- Try an entire segment at once. The comparison always receives the
segment in source order, including for a backwards match. -/
def consume (width : Nat) (test : List m.Character → Bool) : Matcher m d := fun input x k =>
  if fits : width ≤ d.remaining input.length x.index then
    let j := match d with | .forward => x.index + width | .backward => x.index - width
    have bound : j ≤ input.length := by
      have := x.bounded
      cases d <;> simp only [j, Direction.remaining] at fits ⊢ <;> omega
    have progress : d.advances x.index j := by
      cases d <;> simp [j, Direction.advances]
    if test ((input.drop (min x.index j)).take width) then
      k {x with index := j, bounded := bound} progress
    else none
  else none

/-- BackreferenceMatcher scans the entire list, even after finding a
participating group. Capture numbers in the specification start at one. -/
def participatingCapture (captures : List (Option (CaptureRange n))) (groups : List Nat) :
    Except MatcherAssertion (Option (CaptureRange n)) := do
  let mut participating := none
  for i in groups do
    let j + 1 := i | throw .captureIndex
    let some current := captures[j]? | throw .captureIndex
    if current.isSome then
      participating := current
  return participating

def backreferenceMatcher (record : Record m) (groups : List Nat) : Matcher m d := fun input x k =>
  match participatingCapture x.captures groups with
  | .error err => some (.error err)
  | .ok none => k x (d.refl _)
  | .ok (some r) =>
    let width := r.stop - r.start
    let fold := canonicalize m record.ignoreCase
    let wanted := ((input.drop r.start).take width).map fold
    consume (m := m) (d := d) width (fun actual => actual.map fold == wanted) input x k

def literalMatcher (record : Record m) (char : m.Character) : Matcher m d :=
  consume 1 fun actual => actual.map (canonicalize m record.ignoreCase) ==
    [canonicalize m record.ignoreCase char]

def dotMatcher (record : Record m) : Matcher m d :=
  consume 1 fun actual => record.dotAll || !actual.any (isLineTerminator (m := m))

open Classical in
noncomputable def characterSetMatcher (record : Record m) (cs : CharSet m)
    (invert : Bool) :
    Matcher m d :=
  consume 1 fun actual =>
    let fold := canonicalize m record.ignoreCase
    decide (∃ a, cs.contains a ∧ [fold a] = actual.map fold) != invert

/- Group the sequence alternatives by length. For a fixed length all
successful alternatives have identical end indices and captures. Lengths
larger than the available input necessarily fail before invoking k. -/
open Classical in
noncomputable def classMatcher (record : Record m) (cs : CharSet m)
    (invert : Bool) : Matcher m d :=
  if m ≠ .unicodeSets ∨ cs.onlyCharacters then characterSetMatcher record cs invert
  else fun input x k =>
    let fold := canonicalize m record.ignoreCase
    ((List.range (d.remaining input.length x.index + 1)).reverse).findSome? fun width =>
      consume (m := m) (d := d) width
        (fun actual => decide (∃ s, cs.mem s ∧ s.map fold = actual.map fold)) input x k

end Ecma262.RegExp
