module

public import Ecma262.RegExp.Input

@[expose] public section

namespace Ecma262.RegExp
open Grammar

/-- The lexical production has four children. In the syntactic grammar
the token wraps that entire production, including both slash terminals.
Read the two matched spans directly, without searching for delimiters. -/
def lexicalLiteralText (tree : Node) : Option (Source × Source) := do
  let .production .RegularExpressionLiteral span _
    [.terminal start, .production .RegularExpressionBody body _ _,
     .terminal stop, .production .RegularExpressionFlags flags _ _] := tree | none
  guard (sourceText start == [47] && sourceText stop == [47])
  let pattern := sourceText body
  let modifiers := sourceText flags
  guard (!pattern.isEmpty && sourceText span == [47] ++ pattern ++ [47] ++ modifiers)
  return (pattern, modifiers)

def literalText : Node → Option (Source × Source)
  | .token .RegularExpressionLiteral t [tree]
  | .production .PrimaryExpression _ _ [.token .RegularExpressionLiteral t [tree]] => do
    guard (t.text == sourceText tree.span)
    lexicalLiteralText tree
  | tree => lexicalLiteralText tree

def bodyText (literal : Node) : Option Source := (literalText literal).map Prod.fst

def flagText (literal : Node) : Option Source := (literalText literal).map Prod.snd

def literalFlagsValid (flags : Source) : Bool :=
  flags.all [100,103,105,109,115,117,118,121].contains && decide flags.Nodup

/-- In BMP mode each individual UTF-16 code unit becomes a code point.
In Unicode modes retain the original source, including any surrogate
code points, without a UTF-16 encode/decode round trip. -/
def literalPatternText (body : Source) (u v : Bool) : Source :=
  if u || v then body else (body.flatMap UTF16.encode).map UTF16.single

/-- CodePointsToString is needed only after the flags check and only
in the mode where pattern input consists of UTF-16 code units. -/
def patternInRange (body flags : Source) : Bool :=
  flags.contains 117 || flags.contains 118 || decide ((body.flatMap UTF16.encode).length < 2^53)

def readable (literal : Node) : Bool :=
  match literalText literal with
  | none => false
  | some (body,flags) => !literalFlagsValid flags || patternInRange body flags

def literalPattern (annexB : Bool) (body flags : Source) (result : Option Node) : Prop :=
  let u := flags.contains 117
  let v := flags.contains 118
  patternInRange body flags = true ∧ ParsePattern annexB (literalPatternText body u v) u v result

def isValidRegularExpressionLiteral (annexB : Bool) (literal : Node) : Prop :=
  ∃ body flags, literalText literal = some (body,flags) ∧ literalFlagsValid flags = true ∧
    ∃ tree, literalPattern annexB body flags (some tree)

/-- Rejection requires invalid flags or a proof of unsuccessful pattern
parsing. An unrelated parse node does not witness a literal syntax error. -/
def literalEarlyError (annexB : Bool) (literal : Node) : Prop :=
  ∃ body flags, literalText literal = some (body,flags) ∧
    (literalFlagsValid flags = false ∨ literalPattern annexB body flags none)

theorem readable_error (bad : literalEarlyError a l) : readable l = true := by
  obtain ⟨body,flags,eq,bad⟩ := bad
  rcases bad with no|⟨ok,_⟩ <;> simp_all [readable]

theorem readable_valid (good : isValidRegularExpressionLiteral a l) : readable l = true := by
  obtain ⟨body,flags,eq,_,_,ok,_⟩ := good
  simp [readable,eq,ok]

theorem literal_error_iff {literal : Node} (annexB : Bool) (available : readable literal = true) :
    literalEarlyError annexB literal ↔ ¬isValidRegularExpressionLiteral annexB literal := by
  unfold readable at available
  split at available
  · contradiction
  · rename_i body flags matched
    simp only [literalEarlyError,isValidRegularExpressionLiteral,matched,Option.some.injEq,
      Prod.mk.injEq,and_assoc,literalPattern,ParsePattern]
    cases ok : literalFlagsValid flags
    · simp [ok]
    · simp [ok] at available
      simp [ok,available]

theorem literal_disjoint (annexB : Bool) {literal : Node} (bad : literalEarlyError annexB literal) :
    ¬isValidRegularExpressionLiteral annexB literal :=
  (literal_error_iff annexB (readable_error bad)).mp bad

end Ecma262.RegExp


namespace Ecma262.Grammar

/-- CodePointsToString on BodyText and FlagText, for the RegExpCreate
call performed when the literal is evaluated. -/
def Node.regExpLiteral (literal : Node) : Option (JSString × JSString) := do
  let (body,flags) ← RegExp.literalText literal
  return (← fromUnits (body.flatMap UTF16.encode), ← fromUnits (flags.flatMap UTF16.encode))

end Ecma262.Grammar
