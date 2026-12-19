module

public import Ecma262.RegExp.Static.Groups
public import Ecma262.RegExp.Static.Strings
public import Ecma262.RegExp.AnnexAudit.Recursive

@[expose] public section

namespace Ecma262.RegExp
open Grammar

def validModifiers (enabled : List Nat) (disabled : Option (List Nat)) : Bool :=
  match disabled with
  | none => decide enabled.Nodup
  | some off => !(enabled.isEmpty && off.isEmpty) && decide (enabled ++ off).Nodup

def orderedEndpoints (left right : Node) : Bool :=
  match characterValue left, characterValue right with
  | some a,some b => decide (a ≤ b)
  | _,_ => false

/-- Only Annex B's BMP grammar permits a character class escape as
an endpoint. In that case the range becomes a union at compilation. -/
def validClassRange (annexB unicode : Bool) (left right : Node) : Bool :=
  if isCharacterClass left || isCharacterClass right then annexB && !unicode
  else orderedEndpoints left right

def validRegExpIdentifierChar (start : Bool) (node : Node) : Bool := Id.run do
  let some p := regExpIdentifierCodePoint node | return false
  match node.children with
  | [.production .UnicodeLeadSurrogate ..,.production .UnicodeTrailSurrogate ..] =>
    return if start then ID_Start p.val else ID_Continue p.val
  | _ => return identifierCharAllowed start p

/-- The enclosing pattern supplies forward references and the v flag.
In the pinned Annex B, the additional ExtendedAtom early error is the
InvalidBracedQuantifier production. The substitution of ExtendedAtom
for Atom in CompileAtom is local to that runtime operation. -/
def validPatternNode (annexB unicodeSets : Bool) (pattern : Node) (count : Nat)
    (node : Node) : Bool :=
  match node with
  | .production .QuantifierPrefix _ _ [_,lo,_,hi,_] =>
    decide (numeralValue 10 lo.text ≤ numeralValue 10 hi.text)
  | .production .Atom _ _ [_,on,_,_,_] => validModifiers on.text none
  | .production .Atom _ _ [_,on,_,off,_,_,_] => validModifiers on.text (some off.text)
  | .production .ExtendedAtom _ _ [.production .InvalidBracedQuantifier ..] => false
  | .production .AtomEscape _ _ [_,name@(.production .GroupName ..)] =>
    (groupSpecifiersThatMatch pattern name).any (fun matchesList => !matchesList.isEmpty)
  | .production .AtomEscape _ _ [esc@(.production .DecimalEscape ..)] =>
    decide (capturingGroupNumber esc ≤ count)
  | .production .NonemptyClassRanges _ params [left,_,right,_]
  | .production .NonemptyClassRangesNoDash _ params [left,_,right,_] =>
    validClassRange annexB (params .UnicodeMode) left right
  | .production .RegExpIdentifierStart .. => validRegExpIdentifierChar true node
  | .production .RegExpIdentifierPart .. => validRegExpIdentifierChar false node
  | .production .UnicodePropertyValueExpression .. => validPropertyExpression unicodeSets node
  | .production .CharacterClassEscape _ _ [op,expr,_] =>
    op.text != [80,123] || !mayContainStrings expr
  | .production .CharacterClass _ _ [op,contents,_]
  | .production .NestedClass _ _ [op,contents,_] =>
    op.text != [91,94] || !mayContainStrings contents
  | .production .ClassSetRange _ _ [left,_,right] => orderedEndpoints left right
  | _ => true

/-- Early errors are separate from recognition by the Pattern grammar.
A capture count of 2^32 - 1 is already too large. -/
def validPattern (annexB : Bool) (pattern : Node) : Bool := Id.run do
  let .production .Pattern _ params _ := pattern | return false
  let count := countLeftCapturingParensWithin pattern
  unless count < 2^32 - 1 && validGroupNames pattern do return false
  return pattern.fold fun n below =>
    validPatternNode annexB (params .UnicodeSetsMode) pattern count n && below.all id

namespace PatternGrammar

def config (annexB unicode named : Bool) (count : Nat) : Config :=
  {annexB,unicodePattern := unicode,namedCaptures := named,captureCount := count}

def arguments (unicode sets named : Bool) : List Argument :=
  [if unicode then .on .UnicodeMode else .off .UnicodeMode,
   if sets then .on .UnicodeSetsMode else .off .UnicodeSetsMode,
   if named then .on .NamedCaptureGroups else .off .NamedCaptureGroups]

/-- ParseText for the Pattern goal consumes a code-point stream directly.
The capture count used to disambiguate a decimal escape must be the
count of this very derivation, so it includes forward captures. -/
def accepted (annexB unicode sets named : Bool) (source : Source) (tree : Node) : Prop :=
  ∃ count, ∃ d : Parse (config annexB unicode named count) .Pattern
      (arguments unicode sets named) (input source),
    recursivelyOrdered d ∧ root d = tree ∧ count = countLeftCapturingParensWithin tree ∧
    validPattern annexB tree = true

/-- Annex B starts a BMP pattern with named references disabled. Only
a successful first parse containing GroupName triggers the second pass.
This tests the parsed grammar symbol, not a substring of the source. -/
def success (annexB : Bool) (source : Source) (u v : Bool) (tree : Node) : Prop :=
  if u && v then False
  else if annexB && !(u || v) then
    ∃ first, accepted true false false false source first ∧
      if first.contains .GroupName then accepted true false false true source tree
      else tree = first
  else accepted annexB (u || v) v true source tree

end PatternGrammar

/-- The result observable by RegExpInitialize. Rejection requires proof
that there is no successful parse satisfying the priority and early
error constraints, never just failure to find a witness. -/
def ParsePattern (annexB : Bool) (source : Source) (u v : Bool) : Option Node → Prop
  | some tree => PatternGrammar.success annexB source u v tree
  | none => ¬ ∃ tree, PatternGrammar.success annexB source u v tree

/-- A SyntaxError is represented by the same fault kind used at other
ECMAScript throw sites. Keep the nonempty list when a caller needs the
diagnostic result rather than RegExpInitialize's success/failure view. -/
def parsePatternResult (annexB : Bool) (source : Source) (u v : Bool) :
    Except (List Fault) Node → Prop
  | .ok tree => ParsePattern annexB source u v (some tree)
  | .error errors => ParsePattern annexB source u v none ∧
      errors ≠ [] ∧ ∀ e ∈ errors, e = .syntaxError

end Ecma262.RegExp
