module

public import Ecma262.RegExp.CharSet
public import Ecma262.RegExp.Static
public import Ecma262.RegExp.Matcher

@[expose] public section

namespace Ecma262.RegExp
open Grammar
variable {m : Mode} {d : Direction}

def compileQuantifierPrefix (node : Node) : Option (Nat × Option Nat) := do
  match node.children with
  | [op] =>
    match op.text with
    | [42] => return (0,none)
    | [43] => return (1,none)
    | [63] => return (0,some 1)
    | _ => none
  | [_,digits,ending] =>
    let n := numeralValue 10 digits.text
    return (n, if ending.text == [125] then some n else none)
  | [_,lo,_,hi,_] => return (numeralValue 10 lo.text,some (numeralValue 10 hi.text))
  | _ => none

def compileQuantifier (node : Node) : Option Quantifier := do
  let (lo,hi) ← compileQuantifierPrefix (← node.children.head?)
  return ⟨lo,hi,node.children.length == 1⟩

def disjointModifiers (add remove : List Nat) : Bool :=
  !add.any remove.contains

/-- UpdateModifiers has an assertion, distinct from the early errors on
Atom. The Annex B ExtendedAtom production also calls this operation. -/
def updateModifiers (record : Record m) (add remove : List Nat) : Record m :=
  let updated := fun n old => !remove.contains n && (add.contains n || old)
  {record with
    ignoreCase := updated 105 record.ignoreCase,
    multiline := updated 109 record.multiline, dotAll := updated 115 record.dotAll}

/-- A diagnostic for the informative UpdateModifiers assertion.
The specified remove-first branch still determines each resulting flag. -/
def modifierAssertionsHold (pattern : Node) : Bool :=
  pattern.fold fun n below =>
    below.all id && match n with
    | .production .Atom _ _ [_,on,_,off,_,_,_]
    | .production .ExtendedAtom _ _ [_,on,_,off,_,_,_] => disjointModifiers on.text off.text
    | _ => true

def characterMatcher (record : Record m) (value : Nat) : Option (Matcher m d) :=
  if h : value < (if m == .bmp then 65536 else 1114112) then
    some (literalMatcher record ⟨value,h⟩)
  else none

/-- A compiler receives the child position in its enclosing Pattern and
the flags and direction in force at this point in the traversal. -/
abbrev Compiler (m : Mode) :=
  List Nat → Record m → (d : Direction) → Option (Matcher m d)

def compileAssertion (path : List Nat) (record : Record m) (dir : Direction)
    (node : Node) (children : List (Compiler m)) : Option (Matcher m dir) := do
  match node.children,children with
  | [.production .QuantifiableAssertion ..],[sub] => sub (path ++ [0]) record dir
  | [tok],_ =>
    match tok.text with
    | [94] => return beginAssertion record
    | [36] => return endAssertion record
    | [92,98] => return boundaryAssertion record true
    | [92,66] => return boundaryAssertion record false
    | _ => none
  | [op,_,_],[_,sub,_] =>
    let backwards := op.text.contains 60
    let inner := if backwards then Direction.backward else .forward
    return lookaround (← sub (path ++ [1]) record inner) (op.text.getLast? == some 61)
  | _,_ => none

namespace Compilation

/-- At each Atom at most one branch compiles a character set. The class
depends on the local ignoreCase flag, which can change under modifiers. -/
inductive Request where
  | none
  | escape (esc : Node)
  | bracket (cls : Node)

def escapeRequest (node : Node) : Request :=
  match node.children with
  | [esc@(.production .CharacterClassEscape ..)] => .escape esc
  | _ => .none

def request (node : Node) : Request :=
  match node.children with
  | [cls@(.production .CharacterClass ..)] => .bracket cls
  | [_,escape] => escapeRequest escape
  | _ => .none

abbrev ClassCode (m : Mode) := Record m → (d : Direction) → Option (Matcher m d)

noncomputable def resolve (annexB : Bool) : Request → ClassCode m
  | .none => fun _ _ => none
  | .escape esc => fun record _ => do
    return classMatcher record (← compileToCharSet m record.ignoreCase esc annexB) false
  | .bracket cls => fun record _ => do
    let cc ← compileCharacterClass m record.ignoreCase cls annexB
    return classMatcher record cc.charSet cc.invert

def escapeWith (code : ClassCode m) (pattern : Node) (record : Record m)
    (node : Node) : Option (Matcher m d) := do
  match node.children with
  | [dec@(.production .DecimalEscape ..)] =>
    let n := capturingGroupNumber dec
    guard (0 < n ∧ n ≤ record.capturingGroupsCount)
    return backreferenceMatcher record [n]
  | [esc@(.production .CharacterEscape ..)] =>
    characterMatcher record (← characterValue esc)
  | [.production .CharacterClassEscape ..] => code record d
  | [_,name@(.production .GroupName ..)] =>
    let groups ← groupSpecifiersThatMatch pattern name
    let indices ← groups.mapM fun loc => countLeftCapturingParensBefore pattern loc.path
    return backreferenceMatcher record indices
  | _ => none

def atomWith (code : ClassCode m) (pattern : Node) (path : List Nat)
    (record : Record m) (dir : Direction) (node : Node) (children : List (Compiler m)) :
    Option (Matcher m dir) := do
  match node.children,children with
  | [.production .CharacterClass ..],_ => code record dir
  | [tok@(.terminal _)],_ =>
    match tok.text with
    | [46] => return dotMatcher record
    | [92] => characterMatcher record 92
    | _ => none
  | [char],_ =>
    let [value] := char.text | none
    characterMatcher record value
  | [_,escape],_ => escapeWith code pattern record escape
  | [_,_,_],[_,sub,_] =>
    return capture (← countLeftCapturingParensBefore pattern path) (← sub (path ++ [1]) record dir)
  | [_,_,_,_],[_,_,sub,_] =>
    return capture (← countLeftCapturingParensBefore pattern path) (← sub (path ++ [2]) record dir)
  | [_,add,_,_,_],[_,_,_,sub,_] =>
    sub (path ++ [3]) (updateModifiers record add.text []) dir
  | [_,add,_,remove,_,_,_],[_,_,_,_,_,sub,_] =>
    sub (path ++ [5]) (updateModifiers record add.text remove.text) dir
  | _,_ => none

def step (code : ClassCode m) (pattern node : Node) (children : List (Compiler m)) : Compiler m :=
  fun path record dir => do
    match node.symbol,children with
    | some .Pattern,[sub] | some .Disjunction,[sub] | some .Term,[sub] =>
      sub (path ++ [0]) record dir
    | some .Disjunction,[left,_,right] =>
      return matchTwoAlternatives (← left (path ++ [0]) record dir) (← right (path ++ [2]) record dir)
    | some .Alternative,[] => return emptyMatcher
    | some .Alternative,[before,term] =>
      return matchSequence (← before (path ++ [0]) record dir) (← term (path ++ [1]) record dir)
    | some .Term,[sub,_] =>
      let [atom,q] := node.children | none
      let base ← countLeftCapturingParensBefore pattern path
      return quantified (← sub (path ++ [0]) record dir) (← compileQuantifier q)
        base (countLeftCapturingParensWithin atom)
    | some .Assertion,_ | some .QuantifiableAssertion,_ =>
      compileAssertion path record dir node children
    | some .Atom,_ | some .ExtendedAtom,_ =>
      atomWith code pattern path record dir node children
    | _,_ => none

noncomputable def emit (pattern : Node) (annexB : Bool) (node : Node)
    (children : List (Compiler m)) : Compiler m :=
  step (resolve annexB (request node)) pattern node children

end Compilation

open Compilation

noncomputable def compileAtomEscape (pattern : Node) (annexB : Bool) (record : Record m)
    (node : Node) : Option (Matcher m d) :=
  escapeWith (resolve annexB (escapeRequest node)) pattern record node

noncomputable def compileAtom (pattern : Node) (annexB : Bool) (path : List Nat)
    (record : Record m) (dir : Direction) (node : Node) (children : List (Compiler m)) :
    Option (Matcher m dir) :=
  atomWith (resolve annexB (request node)) pattern path record dir node children

noncomputable def compileSubpattern (pattern : Node) (annexB : Bool) : Compiler m :=
  pattern.fold (emit pattern annexB)

abbrev PatternMatcher (m : Mode) :=
  (input : List m.Character) → (index : Nat) → index ≤ input.length → MatcherResult input.length

/-- Compilation failure is separate from failure of a match. An unhandled
parse tree never stands for a pattern that simply matches no input. -/
noncomputable def compile (pattern : Node) (annexB : Bool) (record : Record m) :
    Option (PatternMatcher m) := do
  let matcher ← compileSubpattern pattern annexB [] record .forward
  return compilePattern record matcher

end Ecma262.RegExp
