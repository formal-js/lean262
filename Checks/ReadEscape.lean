import Ecma262.RegExp.Reader.Escape

namespace Checks.ReadEscape
open Ecma262 Ecma262.Grammar Ecma262.RegExp

/-- Every successful reader result preserves capture names and numbers,
and preserves the entire match result at every input and starting index. -/
theorem preserves (slots : Slots) (fuel : Nat) {out : JSString}
    (found : (Reader.escapePattern slots fuel).map Subtype.val = some out) :
    Escape.literal out slots.flags ∧
    ∃ tree, Escape.parses slots out tree ∧ captureNames tree = captureNames slots.pattern ∧
      ∀ s i, matchAt slots s i = matchAt {slots with source := out, pattern := tree} s i := by
  obtain ⟨⟨sout,valid⟩,_,rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨_,_,literal,tree,parsed,⟨matcher,h₁,h₂⟩,_,oldNames,newNames⟩ := valid
  refine ⟨literal,tree,parsed,newNames.trans oldNames.symm,fun s i => ?_⟩
  change compile tree slots.annexB
    {slots with source := sout,pattern := tree}.record = some matcher at h₂
  simp only [matchAt,h₁,h₂]

private def slots? (source flags : JSString) (annex : Bool) : Option Slots := do
  let p ← (Reader.parsePattern annex source flags 200000).toOption
  return ⟨source,flags,← p.val,annex⟩

private def checked (source : JSString) (flags : JSString := JSString.empty)
    (annex : Bool := false) : Option JSString := do
  let slots ← slots? source flags annex
  return (← Reader.escapePattern slots 200000).val

private def dots : JSString := ⟨[46,43],by decide⟩
private def lone : JSString := ⟨[0xd800],by decide⟩
private def pair : JSString := ⟨[0xd83d,0xde00],by decide⟩
private def unicodeFlag : JSString := ⟨[117],by decide⟩
private def setFlag : JSString := ⟨[118],by decide⟩
private def group : JSString := ⟨[40,63,60,120,62,97,41,92,107,60,120,62],by decide⟩
private def slashClass : JSString := ⟨[91,47,93],by decide⟩
private def escapedSlash : JSString := ⟨[92,47],by decide⟩

#guard checked dots == some dots
#guard checked dots JSString.empty true == some dots
#guard checked lone == some lone
#guard checked lone unicodeFlag == some lone
#guard checked pair == some pair
#guard checked pair setFlag == some pair
#guard checked group unicodeFlag == some group
#guard checked slashClass == some slashClass
#guard checked escapedSlash unicodeFlag == some escapedSlash
#guard checked JSString.empty == some Reader.Respell.emptyGroup
#guard checked JSString.empty JSString.empty true == some Reader.Respell.emptyGroup
#guard checked JSString.empty unicodeFlag == some Reader.Respell.emptyGroup
#guard checked JSString.empty setFlag == some Reader.Respell.emptyGroup
#guard checked dots ⟨[103,103],by decide⟩ == none
#guard checked dots ⟨[117,118],by decide⟩ == none

-- Neither exhaustion nor a mismatched internal tree can certify a result.
#guard (slots? dots JSString.empty false).any fun slots =>
  (Reader.escapePattern slots 0).isNone &&
  (Reader.escapePattern {slots with source := lone} 200000).isNone

private def slash : JSString := ⟨[47],by decide⟩
private def controls : JSString := ⟨[10,13,8232,8233],by decide⟩
private def controlEscapes : JSString :=
  ⟨[92,110,92,114,92,117,50,48,50,56,92,117,50,48,50,57],by decide⟩
private def slashes : JSString := ⟨[97,47,92,47,92,92,47,98],by decide⟩
private def slashEscapes : JSString := ⟨[97,92,47,92,47,92,92,92,47,98],by decide⟩
private def quantified : JSString := ⟨[40,47,124,46,41,43],by decide⟩
private def quantifiedEscaped : JSString := ⟨[40,92,47,124,46,41,43],by decide⟩
private def modified : JSString := ⟨[40,63,105,58,47,97,41],by decide⟩
private def modifiedEscaped : JSString := ⟨[40,63,105,58,92,47,97,41],by decide⟩

#guard checked slash == some escapedSlash
#guard checked slash JSString.empty true == some escapedSlash
#guard checked slash unicodeFlag == some escapedSlash
#guard checked slash setFlag == some escapedSlash
#guard checked controls == some controlEscapes
#guard checked controls JSString.empty true == some controlEscapes
#guard checked controls unicodeFlag == some controlEscapes
#guard checked slashes == some slashEscapes
#guard checked slashes JSString.empty true == some slashEscapes
#guard checked quantified == some quantifiedEscaped
#guard checked quantified unicodeFlag == some quantifiedEscaped
#guard checked modified unicodeFlag == some modifiedEscaped

private def named : JSString := ⟨[40,63,60,120,62,47,41,92,107,60,120,62],by decide⟩
private def namedEscaped : JSString := ⟨[40,63,60,120,62,92,47,41,92,107,60,120,62],by decide⟩
private def backref : JSString := ⟨[40,47,41,92,49],by decide⟩
private def backrefEscaped : JSString := ⟨[40,92,47,41,92,49],by decide⟩
private def assertions : JSString := ⟨[94,40,63,61,47,41,92,100,36],by decide⟩
private def assertionsEscaped : JSString := ⟨[94,40,63,61,92,47,41,92,100,36],by decide⟩
private def slashedClass : JSString := ⟨[91,47,93,47,91,97,45,122,93],by decide⟩
private def slashedClassEscaped : JSString := ⟨[91,47,93,92,47,91,97,45,122,93],by decide⟩

#guard checked named unicodeFlag == some namedEscaped
#guard checked named JSString.empty true == some namedEscaped
#guard checked backref == some backrefEscaped
#guard checked assertions == some assertionsEscaped
#guard checked assertions JSString.empty true == some assertionsEscaped
#guard checked slashedClass unicodeFlag == some slashedClassEscaped

-- Raw line breaks within classes require checking character values,
-- ranges, nested sets and class string disjunctions after re-parsing.
private def within : JSString := ⟨[91,10,93],by decide⟩
private def withinEscaped : JSString := ⟨[91,92,110,93],by decide⟩
private def interval : JSString := ⟨[91,94,10,45,13,97,93],by decide⟩
private def intervalEscaped : JSString := ⟨[91,94,92,110,45,92,114,97,93],by decide⟩
private def nestedClass : JSString := ⟨[91,91,10,93,38,38,91,94,13,93,93],by decide⟩
private def nestedEscaped : JSString := ⟨[91,91,92,110,93,38,38,91,94,92,114,93,93],by decide⟩
private def strings : JSString := ⟨[91,92,113,123,97,10,124,13,98,125,93],by decide⟩
private def stringsEscaped : JSString := ⟨[91,92,113,123,97,92,110,124,92,114,98,125,93],by decide⟩

#guard checked within == some withinEscaped
#guard checked within JSString.empty true == some withinEscaped
#guard checked within unicodeFlag == some withinEscaped
#guard checked within setFlag == some withinEscaped
#guard checked interval == some intervalEscaped
#guard checked interval unicodeFlag == some intervalEscaped
#guard checked interval setFlag == some intervalEscaped
#guard checked nestedClass setFlag == some nestedEscaped
#guard checked strings setFlag == some stringsEscaped

end Checks.ReadEscape
