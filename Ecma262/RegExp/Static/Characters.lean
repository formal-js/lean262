module

public import Ecma262.Grammar.Literal

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp
open Grammar

/-- On ClassAtom, ClassAtomNoDash and ClassEscape the only true chain
production ends with CharacterClassEscape. The Annex B lone reverse
solidus and the control-letter escape have no such child. -/
def isCharacterClass (node : Node) : Bool := node.contains .CharacterClassEscape

def surrogatePoint (lead trail : Nat) : Option CodePoint := do
  if h : lead < 65536 ∧ trail < 65536 then
    let l : Unit16 := ⟨lead,h.1⟩
    let t : Unit16 := ⟨trail,h.2⟩
    if valid : UTF16.lead l ∧ UTF16.trail t then return UTF16.pair l t valid
  none

private def hex (digits : List Nat) := NumericText.readDigits ⟨16,by decide⟩ digits

/-- The grammar decides whether adjacent escaped surrogates are one
RegExpUnicodeEscapeSequence or two separate characters. -/
def unicodeEscapeValue (node : Node) : Option Nat := do
  match node.children with
  | [_,lead,_,trail] => return (← surrogatePoint (← hex lead.text) (← hex trail.text)).val
  | [_,digits] | [_,digits,_] => hex digits.text
  | _ => none

private def singlePoint (node : Node) : Option Nat := do
  let [p] := node.text | none
  return p

/-- CharacterValue follows the matched production. In particular a
digit matched by IdentityEscape, an octal digit, and the null escape
can have identical source spellings but different values. -/
def characterValue (node : Node) : Option Nat :=
  node.fold fun n below => do
    match n with
    | .production .ClassAtom _ _ [.terminal _] => return 45
    | .production .ClassAtomNoDash _ _ [.terminal _] => return 92
    | .production .ClassEscape _ _ [.terminal _] =>
      if n.text = [98] then return 8 else return 45
    | .production .ClassSetCharacter _ _ [.terminal _] => return 8
    | .production .CharacterEscape _ _ [.terminal _] => return 0
    | .production .CharacterEscape _ _ [_,letter]
    | .production .ClassEscape _ _ [_,letter] => return (← singlePoint letter) % 32
    | .production .ControlEscape .. => return characterEscape (← singlePoint n)
    | .production .HexEscapeSequence .. => hex n.text.tail
    | .production .RegExpUnicodeEscapeSequence .. => unicodeEscapeValue n
    | .production .HexLeadSurrogate .. | .production .HexTrailSurrogate ..
    | .production .HexNonSurrogate .. | .production .Hex4Digits .. => hex n.text
    | .production .LegacyOctalEscapeSequence .. => NumericText.readDigits ⟨8,by decide⟩ n.text
    | .production .SourceCharacter .. | .production .IdentityEscape ..
    | .production .ClassSetReservedPunctuator .. => singlePoint n
    | .production .ClassAtomNoDash .. | .production .ClassSetCharacter .. =>
      match below with
      | [v] | [_,v] => v
      | _ => none
    | .production .ClassAtom .. | .production .ClassEscape ..
    | .production .CharacterEscape .. =>
      let [v] := below | none
      v
    | _ => none

end Ecma262.RegExp
