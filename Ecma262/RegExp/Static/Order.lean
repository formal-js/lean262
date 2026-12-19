module

public import Ecma262.Grammar.Tree

@[expose] public section

namespace Ecma262.RegExp.PatternGrammar
open Grammar

/-- The Annex B ordering applies to its own list of productions, not
to general grammar choices such as the left-recursive Alternative.
For Unicode escapes the two-surrogate rule precedes the single lead,
so an adjacent eligible trail always binds to the nearest lead. -/
def orderedChoice (c : Config) (nt : NT) : Bool :=
  nt == .RegExpUnicodeEscapeSequence ||
    (c.annexB && !c.unicodePattern &&
      [NT.Term,.Assertion,.QuantifiableAssertion,.ExtendedAtom,.InvalidBracedQuantifier,
       .ExtendedPatternCharacter,.AtomEscape,.CharacterEscape,.IdentityEscape,
       .SourceCharacterIdentityEscape,.ClassAtomNoDash,.ClassEscape,.ClassControlLetter].contains nt)

def matchesRule (c : Config) (g : NT → List Rule) (env : Env) (source : Stream)
    (rule : Rule) : Prop :=
  (∀ p b, (p,b) ∈ rule.conditions → env p = b) ∧
  ∃ part rest, source = part ++ rest ∧ rule.check.holds c (spelling part) = true ∧
    Nonempty (Derivation c g env rule.rhs source rest)

/-- Test earlier alternatives at the same input position and with the
same parameters. They need not consume the same number of characters.
This distinction matters for identity escapes and quantified terms. -/
def firstMatch (c : Config) (g : NT → List Rule) (env : Env) (nt : NT) (source : Stream)
    (rule : Rule) : Prop :=
  orderedChoice c nt = true →
    ∃ before after, g nt = before ++ rule :: after ∧
      ∀ prior ∈ before, ¬matchesRule c g env source prior

def ordered (d : Derivation c g ρ body ts rest) : Prop :=
  match d with
  | .done => True
  | .chars _ next | .word _ next | .char _ next | .noLT _ next | .look _ next
  | .skip next | .take next => ordered next
  | .call (r := rule) (nt := nt) (ρ := env) (args := args) (part := part) (ts := suffix)
      _ _ sub _ next =>
    firstMatch c g (bindArgs c env args) nt (part ++ suffix) rule ∧ ordered sub ∧ ordered next
  | .token sub next => ordered sub ∧ ordered next

end Ecma262.RegExp.PatternGrammar
