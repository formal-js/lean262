module

public import Ecma262.RegExp.Static.Characters

@[expose] public section

namespace Ecma262.RegExp
open Grammar

/-- Paths from the root use zero-based child indices, counting terminals.
Two identical pieces of syntax at different positions remain distinct. -/
structure LocatedNode where
  node : Node
  path : List Nat

def locatedNodes (nt : NT) (pattern : Node) : List LocatedNode :=
  (pattern.fold (α := List Nat → List LocatedNode) fun node below path =>
    let here := if node.symbol == some nt then [LocatedNode.mk node path] else []
    here ++ below.zipIdx.flatMap fun (child,i) => child (path ++ [i])) []

def isCapturingGroup (node : Node) : Bool :=
  match node with
  | .production .Atom _ _ children | .production .ExtendedAtom _ _ children =>
    match children with
    | [.terminal _, .production .Disjunction .., .terminal _]
    | [.terminal _, .production .GroupSpecifier .., .production .Disjunction .., .terminal _] =>
      true
    | _ => false
  | _ => false

def countLeftCapturingParensWithin (node : Node) : Nat :=
  node.fold fun n below => (isCapturingGroup n).toNat + below.sum

/-- Count all captures in earlier siblings and the capturing ancestors.
The target's own opening parenthesis is not before the target. -/
def countLeftCapturingParensBefore (pattern : Node) : List Nat → Option Nat
  | [] => some 0
  | i :: path => do
    let child ← pattern.children[i]?
    let preceding := (pattern.children.take i).map countLeftCapturingParensWithin
    return (isCapturingGroup pattern).toNat + preceding.sum +
      (← countLeftCapturingParensBefore child path)

def capturingGroupNumber (decimalEscape : Node) : Nat :=
  numeralValue 10 decimalEscape.text

/-- Separation by a disjunction is checked at every depth, including
inside assertions and quantified groups. -/
def mightBothParticipate (pattern : Node) (x y : List Nat) : Bool :=
  !(locatedNodes .Disjunction pattern).any fun split =>
    let left := split.path ++ [0]
    let right := split.path ++ [2]
    split.node.children.length == 3 &&
      ((left.isPrefixOf x && right.isPrefixOf y) || (left.isPrefixOf y && right.isPrefixOf x))

def regExpIdentifierCodePoint (node : Node) : Option CodePoint := do
  match node.children with
  | [_] =>
    let [cp] := node.span.flatMap Token.text | none
    return cp
  | [_,esc@(.production .RegExpUnicodeEscapeSequence ..)] =>
    asPoint (← characterValue esc)
  | [.production .UnicodeLeadSurrogate ..,.production .UnicodeTrailSurrogate ..] =>
    let [lead,trail] := node.text | none
    surrogatePoint lead trail
  | _ => none

def regExpIdentifierCodePoints (node : Node) : Option (List CodePoint) :=
  node.fold fun n below => do
    match n with
    | .production .RegExpIdentifierStart .. | .production .RegExpIdentifierPart .. =>
      return [← regExpIdentifierCodePoint n]
    | _ => return (← below.mapM id).flatten

/-- GroupSpecifier delegates to GroupName. The spelling of the group
name is decoded before comparison, including escaped surrogate pairs. -/
def capturingGroupName (node : Node) : Option JSString := do
  fromUnits ((← regExpIdentifierCodePoints node).flatMap UTF16.encode)

def namedGroups (pattern : Node) : Option (List (LocatedNode × JSString)) :=
  (locatedNodes .GroupSpecifier pattern).mapM fun loc => do
    return (loc,← capturingGroupName loc.node)

def groupSpecifiersThatMatch (pattern name : Node) : Option (List LocatedNode) := do
  let wanted ← capturingGroupName name
  let found ← namedGroups pattern
  return found.filterMap fun (loc,s) => if s = wanted then some loc else none

def validGroupNames (pattern : Node) : Bool := Id.run do
  let some groups := namedGroups pattern | return false
  return groups.all fun (x,a) => groups.all fun (y,b) =>
    x.path == y.path || a != b || !mightBothParticipate pattern x.path y.path

end Ecma262.RegExp
