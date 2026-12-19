module

public import Ecma262.Runtime.StringMethods
public import Ecma262.RegExp.Static
public import Ecma262.RegExp.Input

@[expose] public section

namespace Ecma262.Runtime
open RegExp

def matchBounds (s : JSString) (record : MatchRecord) : Bool :=
  decide (record.start ≤ record.stop ∧ record.stop ≤ s.val.length)

/-- Offsets are UTF-16 code unit indices, including for Unicode patterns.
A reversed range violates the Match Record field domain. -/
def getMatchString (s : JSString) (record : MatchRecord) : Program JSString := do
  unless matchBounds s record do return ← required none
  return StringFn.interval s record.start record.stop

def getMatchIndexPair (r : Realm) (s : JSString) (record : MatchRecord) :
    Program ObjectId := do
  unless matchBounds s record do return ← required none
  createArrayFromList r [.number (Number.ofInt record.start),.number (Number.ofInt record.stop)]

namespace RegExpResults

/-- A capture precedes any nested captures. Each unnamed opening
parenthesis still occupies a position. Strings are decoded by the
same CapturingGroupName operation used by backreferences. -/
def resultCaptureNames (pattern : Grammar.Node) : Option (List (Option JSString)) :=
  pattern.fold fun node below => do
    let nested := (← below.mapM id).flatten
    unless isCapturingGroup node do return nested
    match node.children with
    | [_,spec@(.production .GroupSpecifier ..),_,_] =>
      return some (← capturingGroupName spec) :: nested
    | _ => return none :: nested

def makeGroups (array : ObjectId) (hasGroups : Bool) : Program (Option ObjectId) := do
  let groups ← if hasGroups then do pure (some (← ordinaryObjectCreate none)) else pure none
  createDataPropertyOrThrow array (key "groups") ((groups.map Value.object).getD .undefined)
  return groups

def putGroup (groups : Option ObjectId) (name : JSString) (value : Value) : Program Unit := do
  let some obj := groups | required none
  createDataPropertyOrThrow obj (.str name) value

/-- The position preceding the first capture is the full match. The
very same pair object is stored on the array and, when named, on groups. -/
def putIndices (array : ObjectId) (groups : Option ObjectId) (names : List (Option JSString))
    (index : Nat) (value : Value) : Program Unit := do
  createDataPropertyOrThrow array (← indexKey index) value
  if index > 0 then
    let some name := names[index-1]? | required none
    if let some s := name then putGroup groups s value

/-- A nonparticipating occurrence is written as undefined until a
participating occurrence is found. Subsequent nonparticipating occurrences
are suppressed in both the string-valued and the index-valued groups. -/
def selectGroup (matched : List JSString) (name : Option JSString) (participates : Bool) :
    Option (List JSString × Option JSString) := do
  let some text := name | return (matched,none)
  if matched.contains text then
    guard (!participates)
    return (matched,none)
  return (if participates then matched ++ [text] else matched,some text)

def putCaptures (s : JSString) (array : ObjectId) (groups : Option ObjectId)
    (captures : List (Option MatchRecord)) (names : List (Option JSString)) :
    Program (List (Option JSString)) := do
  unless names.length = captures.length do return ← required none
  let mut matched := []
  let mut chosen := []
  for ((capture,name),i) in (captures.zip names).zipIdx 1 do
    let value ← match capture with
      | none => pure Value.undefined
      | some record => do pure (Value.string (← getMatchString s record))
    createDataPropertyOrThrow array (← indexKey i) value
    let some (next,selected) := selectGroup matched name capture.isSome | return ← required none
    matched := next
    if let some text := selected then putGroup groups text value
    chosen := selected :: chosen
  return chosen.reverse

end RegExpResults

open RegExpResults

def makeMatchIndicesIndexPairArray (r : Realm) (s : JSString)
    (indices : List (Option MatchRecord)) (groupNames : List (Option JSString))
    (hasGroups : Bool) : Program ObjectId := do
  let n := indices.length
  -- The draft's strict inequality is an informative assertion.
  -- At the largest capture count the whole match raises n to 2^32−1,
  -- still a valid ArrayCreate length.
  unless n ≤ 2^32 - 1 ∧ groupNames.length + 1 = n do return ← required none
  let array ← arrayCreate r n
  let groups ← makeGroups array hasGroups
  for (record,i) in indices.zipIdx do
    let value ← match record with
      | none => pure Value.undefined
      | some pair => do pure (Value.object (← getMatchIndexPair r s pair))
    putIndices array groups groupNames i value
  return array

/-- The successful path of RegExpBuiltinExec after updating lastIndex.
The matcher has converted every range to indices into the original String. -/
def regExpResultArray (r : Realm) (s : JSString) (lastIndex : Nat) (result : MatchResult)
    (pattern : Grammar.Node) (hasIndices : Bool) : Program ObjectId := do
  let count := result.captures.length
  unless count = countLeftCapturingParensWithin pattern ∧ count < 2^32 - 1 do
    return ← required none
  let array ← arrayCreate r (count+1)
  createDataPropertyOrThrow array (key "index") (.number (Number.ofInt lastIndex))
  createDataPropertyOrThrow array (key "input") (.string s)
  let whole : MatchRecord := ⟨lastIndex,result.stop⟩
  let matched ← getMatchString s whole
  createDataPropertyOrThrow array (key "0") (.string matched)
  let hasGroups := pattern.contains .GroupName
  let groups ← makeGroups array hasGroups
  let some names := resultCaptureNames pattern | required none
  let groupNames ← putCaptures s array groups result.captures names
  if hasIndices then
    let indices ← makeMatchIndicesIndexPairArray r s (some whole :: result.captures)
      groupNames hasGroups
    createDataPropertyOrThrow array (key "indices") (.object indices)
  return array

end Ecma262.Runtime
