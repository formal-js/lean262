module

public import Ecma262.Grammar.StringNumeric.Normalization

@[expose] public section

namespace Ecma262.Grammar

/-- Remove separators only from the already matched numeric production.
The runtime grammars disable Sep, while source literals can enable it. -/
def Node.digits (node : Node) := node.text.filter (· != 95)

def signedIntegerMV (node : Node) : Option Int := do
  match node with
  | .production .SignedInteger _ _ [digits] =>
    return Int.ofNat (← NumericText.readDigits decimal digits.digits)
  | .production .SignedInteger _ _ [sign,digits] =>
    return Number.signed (sign.text == [45]) (← NumericText.readDigits decimal digits.digits)
  | _ => none

def exponentMV (node : Node) : Option Int := do
  let .production .ExponentPart _ _ [_,signed] := node | none
  signedIntegerMV signed

def nonDecimalMV (node : Node) : Option Nat := do
  match node with
  | .production .NonDecimalIntegerLiteral _ _ [child] => NumericText.nonDecimal child.digits
  | .production .BinaryIntegerLiteral .. | .production .OctalIntegerLiteral ..
  | .production .HexIntegerLiteral .. => NumericText.nonDecimal node.digits
  | _ => none

/-- The legacy octal-like digits in a *non-octal* decimal integer
contribute in base ten. The octal integer production uses base eight. -/
def integerMV (node : Node) : Option Int := do
  match node.symbol with
  | some .DecimalDigit | some .DecimalDigits | some .DecimalIntegerLiteral
  | some .NonZeroDigit | some .NonOctalDigit | some .NonOctalDecimalIntegerLiteral
  | some .LegacyOctalLikeDecimalDigits =>
    return Int.ofNat (← NumericText.readDigits decimal node.digits)
  | some .BinaryDigit | some .BinaryDigits =>
    return Int.ofNat (← NumericText.readDigits ⟨2,by decide⟩ node.digits)
  | some .OctalDigit | some .OctalDigits | some .LegacyOctalIntegerLiteral
  | some .LegacyOctalEscapeSequence =>
    return Int.ofNat (← NumericText.readDigits ⟨8,by decide⟩ node.digits)
  | some .HexDigit | some .HexDigits =>
    return Int.ofNat (← NumericText.readDigits ⟨16,by decide⟩ node.digits)
  | some .ExponentPart => exponentMV node
  | some .SignedInteger => signedIntegerMV node
  | _ => return Int.ofNat (← nonDecimalMV node)

def decimalParts (whole fraction : List Nat) (exponent : Int) : DecimalMV :=
  ⟨whole ++ fraction, exponent - fraction.length⟩

theorem decimalParts_coefficient (whole fraction : List Nat) (e : Int) :
    DecimalMV.value (decimalParts whole fraction e).digits =
      DecimalMV.value whole * 10^fraction.length + DecimalMV.value fraction :=
  DecimalMV.append _ _

/-- Keep the exact coefficient and exponent until RoundMVResult. Both
DecimalLiteral and StrUnsignedDecimalLiteral use the same mathematical
form for every finite spelling. Infinity has no finite MV. -/
def decimalMV (node : Node) : Option DecimalMV := do
  guard (node.symbol == some .DecimalLiteral || node.symbol == some .StrUnsignedDecimalLiteral)
  let (parts,e) ← match node.children.reverse with
    | exp@(.production .ExponentPart ..) :: rest => do pure (rest.reverse,← exponentMV exp)
    | _ => pure (node.children,0)
  match parts with
  | [whole@(.production ..)] => return decimalParts whole.digits [] e
  | [whole@(.production ..),.terminal _] => return decimalParts whole.digits [] e
  | [.terminal _,fraction] => return decimalParts [] fraction.digits e
  | [whole,.terminal _,fraction] => return decimalParts whole.digits fraction.digits e
  | _ => none

inductive NumericMV where
  | integer (value : Int)
  | decimal (value : DecimalMV)
  deriving DecidableEq

def numericMV (node : Node) : Option NumericMV :=
  if node.symbol == some .DecimalLiteral then (decimalMV node).map .decimal
  else (integerMV node).map .integer

/-- The two runtime grammars differ only in their middle symbol at the
outermost production. No numeric token is needed for white space alone. -/
def stringLiteralBody (pieces : List Node) : Option (Option Node) :=
  match pieces with
  | [] | [.production .StrWhiteSpace ..] => some none
  | [body] | [body,.production .StrWhiteSpace ..]
  | [.production .StrWhiteSpace ..,body]
  | [.production .StrWhiteSpace ..,body,.production .StrWhiteSpace ..] => some (some body)
  | _ => none

def strIntegerMV (node : Node) : Option Int := do
  let .production .StrIntegerLiteral _ _ [inner] := node | none
  integerMV inner

def stringIntegerMV (node : Node) : Option Int := do
  let .production .StringIntegerLiteral _ _ pieces := node | none
  match ← stringLiteralBody pieces with
  | none => return 0
  | some body => strIntegerMV body

def strUnsignedDecimalValue (choice : NumericText.Choice) (node : Node) : Option Number := do
  let .production .StrUnsignedDecimalLiteral _ _ pieces := node | none
  if let [.terminal _] := pieces then return .inf false
  return (← decimalMV node).round choice

def strDecimalValue (choice : NumericText.Choice) (node : Node) : Option Number := do
  match node with
  | .production .StrDecimalLiteral _ _ [unsigned] => strUnsignedDecimalValue choice unsigned
  | .production .StrDecimalLiteral _ _ [sign,unsigned] =>
    let n ← strUnsignedDecimalValue choice unsigned
    return if sign.text == [45] then n.unaryMinus else n
  | _ => none

def strNumericValue (choice : NumericText.Choice) (node : Node) : Option Number := do
  match node with
  | .production .StrNumericLiteral _ _ [inner@(.production .NonDecimalIntegerLiteral ..)] =>
    return Number.ofInt (Int.ofNat (← nonDecimalMV inner))
  | .production .StrNumericLiteral _ _ [decimalNode] => strDecimalValue choice decimalNode
  | _ => none

/-- StringNumericValue on matched runtime grammar nodes. Missing values
denote a tree outside the operation's domain, never a syntax failure. -/
def stringNumericValue (choice : NumericText.Choice) (node : Node) : Option Number := do
  match node with
  | .production .StringNumericLiteral _ _ pieces =>
    match ← stringLiteralBody pieces with
    | none => return .zero
    | some body => strNumericValue choice body
  | .production .StrNumericLiteral .. => strNumericValue choice node
  | .production .StrDecimalLiteral .. => strDecimalValue choice node
  | .production .StrUnsignedDecimalLiteral .. => strUnsignedDecimalValue choice node
  | _ => none

/-- Runtime grammar input is code points. These goals do not lex source
tokens, insert semicolons or refine cover productions. -/
abbrev RuntimeParse (nt : NT) (s : JSString) :=
  Parse {} nt [] (input (UTF16.stringToCodePoints s))

inductive StringToNumber (choice : NumericText.Choice) (s : JSString) : Number → Prop where
  | syntaxError (bad : ¬ Nonempty (RuntimeParse .StringNumericLiteral s)) :
      StringToNumber choice s .nan
  | parsed (p : RuntimeParse .StringNumericLiteral s)
      (computed : stringNumericValue choice (root p) = some n) :
      StringToNumber choice s n

inductive StringToBigInt (s : JSString) : Option Int → Prop where
  | syntaxError (bad : ¬ Nonempty (RuntimeParse .StringIntegerLiteral s)) :
      StringToBigInt s none
  | parsed (p : RuntimeParse .StringIntegerLiteral s)
      (computed : stringIntegerMV (root p) = some n) :
      StringToBigInt s (some n)

end Ecma262.Grammar
