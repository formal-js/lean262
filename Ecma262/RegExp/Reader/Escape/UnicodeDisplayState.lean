module

public import Ecma262.RegExp.Reader.Escape.TrailingLiteral

@[expose] public section

namespace Ecma262.RegExp.Reader.UnicodeDisplay
open Grammar

/-- The lexical class in §12.9.5 is flat even in Unicode sets mode.
The first unescaped ']' closes it. The scanner may then enter another
lexical class inside an enclosing ClassSetExpression. -/
inductive State where
  | first | outside | inside | escaped | classEscaped | badStart
  deriving DecidableEq, Repr

open State

/-- Structural state only. The delimiter and line terminator checks
are deliberately separate, so this function also covers raw patterns
that are not yet printable. -/
def advance : State → Nat → State
  | State.first,42 => State.badStart
  | State.first,92 | State.outside,92 => State.escaped
  | State.first,91 | State.outside,91 => State.inside
  | State.first,_ | State.outside,_ | State.escaped,_ => State.outside
  | State.inside,92 => State.classEscaped
  | State.inside,93 => State.outside
  | State.inside,_ | State.classEscaped,_ => State.inside
  | State.badStart,_ => State.badStart

def walk (s : State) (text : List Nat) := text.foldl advance s

theorem append (s : State) (xs ys : List Nat) :
    walk s (xs ++ ys) = walk (walk s xs) ys := List.foldl_append

/-- A finite specification for the possible structural states at the
end of a production. No parse algorithm or assumption about ambiguity
is used to enforce it. -/
inductive Role where
  | pattern | term | outsideOnly | neutral | word | escape | classPart | unknown
  deriving DecidableEq, Repr

def role : NT → Role
  | .Pattern | .Disjunction | .Alternative => .pattern
  | .Term | .Assertion | .Atom | .PatternCharacter | .CharacterClass => .term
  | .Quantifier | .QuantifierPrefix | .RegularExpressionModifiers | .RegularExpressionModifier
  | .GroupSpecifier => .outsideOnly
  | .GroupName | .RegExpIdentifierName | .RegExpIdentifierStart | .RegExpIdentifierPart
  | .IdentifierStartChar | .IdentifierPartChar | .UnicodeIDStart | .UnicodeIDContinue
  | .UnicodeLeadSurrogate | .UnicodeTrailSurrogate => .neutral
  | .ClassContents | .NonemptyClassRanges | .NonemptyClassRangesNoDash | .ClassAtom | .ClassAtomNoDash
  | .ClassSetExpression | .ClassUnion | .ClassIntersection | .ClassSubtraction | .ClassSetRange
  | .ClassSetOperand | .NestedClass | .ClassStringDisjunction | .ClassStringDisjunctionContents
  | .ClassString | .NonEmptyClassString | .ClassSetCharacter => .classPart
  | .ClassEscape | .AtomEscape | .CharacterEscape | .SyntaxCharacter | .IdentityEscape
  | .ClassSetReservedPunctuator | .SourceCharacter => .escape
  | .RegExpUnicodeEscapeSequence | .HexEscapeSequence | .ControlEscape | .DecimalEscape
  | .CharacterClassEscape | .NonZeroDigit => .word
  | .HexLeadSurrogate | .HexTrailSurrogate | .HexNonSurrogate | .Hex4Digits | .CodePoint | .HexDigits
  | .HexDigit | .DecimalDigit | .DecimalDigits | .NumericLiteralSeparator | .AsciiLetter
  | .UnicodePropertyValueExpression | .UnicodePropertyName | .UnicodePropertyNameCharacters
  | .UnicodePropertyValue | .LoneUnicodePropertyNameOrValue | .UnicodePropertyValueCharacters
  | .UnicodePropertyNameCharacter | .UnicodePropertyValueCharacter => .neutral
  | _ => .unknown

def states : List State := [State.first,State.outside,State.inside,State.escaped,State.classEscaped,State.badStart]

theorem member (s : State) : s ∈ states := by cases s <;> simp [states]

def outputs : Role → State → List State
  | .pattern,State.first => [State.first,State.outside]
  | .term,State.first | .term,State.outside | .pattern,State.outside | .outsideOnly,State.outside => [State.outside]
  | .classPart,State.outside | .classPart,State.inside => [State.inside,State.outside]
  | .neutral,State.outside | .word,State.outside | .escape,State.escaped | .word,State.escaped => [State.outside]
  | .neutral,State.inside | .word,State.inside | .escape,State.classEscaped | .word,State.classEscaped => [State.inside]
  | _,_ => states

def atom : Atom → State → List State
  | .opt a,s => s :: atom a s
  | .chars text,s => [walk s text]
  | .look ..,s | .noLT,s => [s]
  | .call nt _,s => outputs (role nt) s
  | .char .any,s => outputs .escape s
  | .char _,s => outputs .neutral s
  | _,_ => states

def sequence : List Atom → State → List State
  | [],s => [s]
  | a :: rest,s => (atom a s).flatMap (sequence rest)

/-- The three productions that derive arbitrary source characters in
unescaped positions rely on their explicit exclusion guards. -/
def guarded : NT → Bool
  | .PatternCharacter | .ClassAtomNoDash | .ClassSetCharacter => true
  | _ => false

def guardCase (nt : NT) (r : Rule) : Bool :=
  guarded nt && match r.check with | .exclude _ => true | _ => false

def approved (nt : NT) (r : Rule) : Bool :=
  guardCase nt r || states.all (fun s =>
    outputs (role nt) s == states || (sequence r.rhs s).all (outputs (role nt) s).contains)

def checked (nt : NT) : Bool := role nt == .unknown || (productions {} nt).all (approved nt)

end Ecma262.RegExp.Reader.UnicodeDisplay
