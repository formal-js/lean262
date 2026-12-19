module

public import Ecma262.Grammar.Tree
public import Ecma262.ParseNumeric
public import Ecma262.Values

@[expose] public section

namespace Ecma262.Grammar

def fromUnits (us : Units) : Option JSString :=
  if h : us.length < 2^53 then some ⟨us,h⟩ else none

def asPoint (n : Nat) : Option CodePoint :=
  if h : n < 1114112 then some ⟨n,h⟩ else none

def unicodeEscape (text : List Nat) : Option CodePoint := do
  let digits ← match text with
    | 117 :: 123 :: ds => some ds.dropLast
    | 117 :: ds => some ds
    | _ => none
  asPoint (← NumericText.readDigits ⟨16,by decide⟩ digits)

def identifierCodePoint (text : List Nat) : Option CodePoint :=
  match text with
  | [n] => asPoint n
  | 92 :: escape => unicodeEscape escape
  | _ => none

def identifierCharAllowed (start : Bool) (p : CodePoint) : Bool :=
  p.val == 36 || (if start then p.val == 95 || ID_Start p.val else ID_Continue p.val)

def identifierCodePoints (root : Node) : Option (List CodePoint) :=
  root.fold fun node children => do
    match node with
    | .production .IdentifierStart .. | .production .IdentifierPart .. =>
      let p ← identifierCodePoint node.text
      guard (identifierCharAllowed (node.symbol == some .IdentifierStart) p)
      return [p]
    | .production .PrivateIdentifier .. =>
      return 35 :: (← children.mapM id).flatten
    | .production .IdentifierReference _ _ [.terminal _]
    | .production .BindingIdentifier _ _ [.terminal _]
    | .production .LabelIdentifier _ _ [.terminal _] => node.text.mapM asPoint
    | _ => return (← children.mapM id).flatten

def identifierStringValue (root : Node) : Option JSString := do
  fromUnits ((← identifierCodePoints root).flatMap UTF16.encode)

def strictReserved : List (List Nat) :=
  ["implements","interface","let","package","private","protected","public","static","yield"].map
    (fun s => s.toList.map Char.toNat)

/-- Applies at IdentifierReference, BindingIdentifier, and LabelIdentifier
nodes. The spelling checked for reserved words is the decoded one. -/
def validIdentifier (strict moduleGoal : Bool) (node : Node) : Bool := Id.run do
  let .production nt _ params _ := node | return false
  let some ps := identifierCodePoints node | return false
  let name := ps.map Fin.val
  let isYield := name == [121,105,101,108,100]
  let isAwait := name == [97,119,97,105,116]
  if isYield && (params .Yield || strict) then return false
  if isAwait && (moduleGoal || params .Await) then return false
  if strictReserved.contains name && strict then return false
  if nt == .BindingIdentifier &&
      (name == [97,114,103,117,109,101,110,116,115] || name == [101,118,97,108]) && strict then
    return false
  return isYield || isAwait || !ReservedWord.contains name

def validNumeric (strict : Bool) (tree : Node) :=
  !(tree.contains .LegacyOctalIntegerLiteral || tree.contains .NonOctalDecimalIntegerLiteral) || !strict

def validString (strict : Bool) (tree : Node) :=
  !(tree.contains .LegacyOctalEscapeSequence || tree.contains .NonOctalDecimalEscapeSequence) || !strict

def numericValue (choice : NumericText.Choice) (node : Node) : Option Value := do
  let .production .NumericLiteral _ _ (first :: rest) := node | none
  let ds := first.text.filter (· != 95)
  match first.symbol with
  | some .DecimalLiteral => return .number (← NumericText.decimalNumber choice ds)
  | some .DecimalBigIntegerLiteral =>
    return .bigint (← NumericText.readDigits decimal ds.dropLast)
  | some .NonDecimalIntegerLiteral =>
    let n ← NumericText.nonDecimal ds
    if rest.isEmpty then return .number (Number.ofInt n)
    return .bigint n
  | some .LegacyOctalIntegerLiteral =>
    return .number (Number.ofInt (← NumericText.readDigits ⟨8,by decide⟩ ds))
  | _ => none

def characterEscape (n : Nat) : Nat :=
  match n with
  | 98 => 8 | 102 => 12 | 110 => 10 | 114 => 13 | 116 => 9 | 118 => 11
  | _ => n

def escapeSV (escape : Node) : Option Units := do
  let [child] := escape.children | none
  match child.symbol with
  | some .CharacterEscapeSequence =>
    let [n] := child.text | none
    return UTF16.encode (← asPoint (characterEscape n))
  | some .HexEscapeSequence =>
    return UTF16.encode (← asPoint (← NumericText.readDigits ⟨16,by decide⟩ child.text.tail))
  | some .UnicodeEscapeSequence => return UTF16.encode (← unicodeEscape child.text)
  | some .LegacyOctalEscapeSequence =>
    return UTF16.encode (← asPoint (← NumericText.readDigits ⟨8,by decide⟩ child.text))
  | some .NonOctalDecimalEscapeSequence =>
    let [n] := child.text | none
    return UTF16.encode (← asPoint n)
  | none => if child.text = [48] then return [0] else none
  | _ => none

def characterSV (node : Node) : Option Units := do
  match node.children with
  | [.production .LineContinuation ..] => return []
  | [_,escape] => escapeSV escape
  | [_] =>
    let [n] := node.text | none
    return UTF16.encode (← asPoint n)
  | _ => none

/-- Decode the lexical derivation before asking whether its UTF-16
elements can be represented by a value of the String type. -/
def stringUnits (tree : Node) : Option Units :=
  tree.fold (α := Option Units) fun node below => do
    match node with
    | .production .SingleStringCharacter .. | .production .DoubleStringCharacter .. =>
      characterSV node
    | _ => return (← below.mapM id).flatten

def stringSV (tree : Node) : Option JSString :=
  (stringUnits tree).bind fromUnits

def literalValue (choice : NumericText.Choice) (strict : Bool) (token : Node) : Option Value := do
  let .token nt t [tree] := token | none
  match nt with
  | .NullLiteral => return .null
  | .BooleanLiteral => return .boolean (t.text.map Fin.val == [116,114,117,101])
  | .NumericLiteral =>
    guard (validNumeric strict tree)
    numericValue choice tree
  | .StringLiteral =>
    guard (validString strict tree)
    return .string (← stringSV tree)
  | _ => none

theorem identifierCodePoints_private (n : Node) (tok : Token) :
    identifierCodePoints (.token .PrivateIdentifier tok [n]) = identifierCodePoints n := by
  change (do return (← [identifierCodePoints n].mapM id).flatten : Option Source) = _
  cases identifierCodePoints n <;> simp

theorem asPoint_coe (p : CodePoint) : asPoint p.val = some p := dite_eq_left p.isLt

end Ecma262.Grammar
