module

public import Ecma262.RegExp.Input
public import Ecma262.Grammar.RegExpLiteral

@[expose] public section

namespace Ecma262.RegExp
open Grammar

namespace Escape

def hex (n : Nat) : Unit16 := digit ⟨n % 16,by omega⟩

def byteEscape (n : Nat) : Units := [92,120,hex (n / 16),hex n]

def unicodeEscape (u : Unit16) : Units :=
  [92,117,hex (u.val / 4096),hex (u.val / 256),hex (u.val / 16),hex u.val]

def control : Nat → Option Unit16
  | 9 => some 116
  | 10 => some 110
  | 11 => some 118
  | 12 => some 102
  | 13 => some 114
  | _ => none

def otherPunctuators : List Nat := [44,45,61,60,62,35,38,33,37,58,59,64,126,39,96,34]

def initialAlphaNumeric (p : CodePoint) : Bool :=
  DecimalDigit.contains [p.val] || decide (65 ≤ p.val ∧ p.val ≤ 90) ||
    decide (97 ≤ p.val ∧ p.val ≤ 122)

end Escape

def encodeForRegExpEscape (p : CodePoint) : Units :=
  if SyntaxCharacter.contains [p.val] || p.val == 47 then 92 :: UTF16.encode p
  else match Escape.control p.val with
    | some letter => [92,letter]
    | none =>
      if Escape.otherPunctuators.contains p.val || NumericText.white p.val ||
          decide (55296 ≤ p.val ∧ p.val < 57344) then
        if p.val ≤ 255 then Escape.byteEscape p.val
        else (UTF16.encode p).flatMap Escape.unicodeEscape
      else UTF16.encode p

/-- StringToCodePoints keeps unpaired surrogates separate and combines
a well-formed pair before the per-code-point escaping step. -/
def escape (s : JSString) : Units :=
  match UTF16.stringToCodePoints s with
  | [] => []
  | p :: ps =>
    let first := if Escape.initialAlphaNumeric p then Escape.byteEscape p.val
                 else encodeForRegExpEscape p
    first ++ ps.flatMap encodeForRegExpEscape

/-- The one-based capture numbers and the decoded names are observable
in the groups and indices properties, in addition to the match state. -/
def captureNames (pattern : Node) : Option (List (Nat × JSString)) := do
  (← namedGroups pattern).mapM fun (loc,name) => do
    return (← countLeftCapturingParensBefore pattern loc.path,name)

def Escape.literal (escaped flags : JSString) : Prop :=
  let body := UTF16.stringToCodePoints escaped
  let suffix := UTF16.stringToCodePoints flags
  ∃ d : Parse {} .RegularExpressionLiteral [] (input ([47] ++ body ++ [47] ++ suffix)),
    bodyText (root d) = some body ∧ flagText (root d) = some suffix

def Escape.parses (slots : Slots) (source : JSString) (tree : Node) : Prop :=
  ParsePattern slots.annexB (text source (hasEitherUnicodeFlag (modeOf slots.flags)))
    (slots.flags.val.contains 117) (slots.flags.val.contains 118) (some tree)

/-- Requiring both compilations to yield the same function expresses
identity of the full results for every input and starting position.
An absent compilation witness cannot satisfy this relation. -/
def Escape.equivalent (slots : Slots) (candidate : Node) : Prop :=
  let other := {slots with pattern := candidate}
  (∃ matcher : PatternMatcher (modeOf slots.flags),
    compile slots.pattern slots.annexB slots.record = some matcher ∧
    compile candidate slots.annexB other.record = some matcher) ∧
  ∃ names, captureNames slots.pattern = some names ∧ captureNames candidate = some names

/-- An admissible result of EscapeRegExpPattern. The enclosing runtime
records its choice for each source and flags pair. The lexical derivation
and the Pattern parse are separate because their grammars differ. -/
def EscapePattern (slots : Slots) (escaped : JSString) : Prop :=
  validFlags slots.flags = true ∧
  Escape.parses slots slots.source slots.pattern ∧
  Escape.literal escaped slots.flags ∧
  ∃ candidate, Escape.parses slots escaped candidate ∧ Escape.equivalent slots candidate

end Ecma262.RegExp
