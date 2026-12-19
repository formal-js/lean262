import Ecma262.RegExp.Reader.Escape.LeafTotal

namespace Checks.LeafTotal
open Ecma262 Ecma262.Grammar Ecma262.RegExp Ecma262.RegExp.Reader
open Ecma262.RegExp.Reader.Respell Ecma262.RegExp.Reader.Respell.Mixed
open Ecma262.RegExp.Reader.Leaf Ecma262.RegExp.Reader.UnicodeRewrite
open Ecma262.RegExp.Reader.EscapedRewrite

/-- Only a total parser result and one of the two Unicode flags are
needed to discharge the compiler-domain check. -/
theorem accepted {source flags : JSString} {tree : Node} {annex : Bool} {budget : Nat}
    (u : Unicode flags) (found : (totalParsePattern annex source flags budget).val = some tree) :
    ∃ fn, compile tree annex (Slots.record ⟨source,flags,tree,annex⟩) = some fn := by
  have defn := congrArg Option.isSome (Executable.compiled_eq ⟨source,flags,tree,annex⟩)
  rw [Option.isSome_map,unicode_compiles u (UnicodeDisplay.read found)] at defn
  exact Option.isSome_iff_exists.mp defn.symm

/-- No assumptions on grammar structure, class nesting, escape spelling,
or capture topology. The stronger theorem also handles line breaks in
any position outside a class and admits the exact output-length bound. -/
theorem no_line_break {source flags : JSString} {tree : Node} {annex : Bool} {budget : Nat}
    (u : Unicode flags) (valid : validFlags flags = true)
    (found : (totalParsePattern annex source flags budget).val = some tree)
    (noBreak : NoBreak ((UTF16.stringToCodePoints source).map Fin.val))
    (small : 6 * source.val.length < 2^53) (fresh again : Nat) :
    let slots : Slots := ⟨source,flags,tree,annex⟩
    ∃ out, EscapePattern slots out ∧ (display slots fresh).map Subtype.val = some out ∧
      (display slots again (some out)).map Subtype.val = some out ∧
      ∃ t, Escape.parses slots out t ∧ captureNames tree = captureNames t ∧
        ∀ s i, (Executable.run slots s i).map Subtype.val =
          (Executable.run {slots with source := out, pattern := t} s i).map Subtype.val := by
  have cs := of_between u (UnicodeDisplay.read found) (Between.noBreak noBreak)
  have fits := Nat.lt_of_le_of_lt (Tail.bound false _) small
  exact ⟨_,(all_display u valid found cs fits fresh again).2⟩

private def units (s : String) : Units :=
  s.toList.flatMap (fun c => UTF16.encode ⟨c.val.toNat,c.valid.elim (by omega) (by omega)⟩)
private def lit (s : String) (h : (units s).length < 2^53 := by decide) : JSString := ⟨units s,h⟩

private def checked (s flags : JSString) (browser : Bool := false) : Option JSString := do
  let t ← (totalParsePattern browser s flags).val
  guard (classesClean t)
  let slots : Slots := ⟨s,flags,t,browser⟩
  guard (Executable.compiled slots).isSome
  let out ← display slots
  return out.val

#guard checked (lit "[\\x00-\\u{10ffff}\\d/]/") (lit "u") ==
  some (lit "[\\x00-\\u{10ffff}\\d/]\\/")
#guard checked (lit "[[a-z]--[\\p{ASCII}]]/") (lit "v") true ==
  some (lit "[[a-z]--[\\p{ASCII}]]\\/")
#guard checked (lit "[\\q{ab||cd}]/\\p{Basic_Emoji}") (lit "v") ==
  some (lit "[\\q{ab||cd}]\\/\\p{Basic_Emoji}")
#guard checked (lit "\\P{scx=Grek}/\\p{Lu}") (lit "iu") ==
  some (lit "\\P{scx=Grek}\\/\\p{Lu}")
#guard checked (lit "[[\\p{gc=Letter}]&&[\\p{Script=Greek}]]/\r") (lit "v") ==
  some (lit "[[\\p{gc=Letter}]&&[\\p{Script=Greek}]]\\/\\r")
#guard checked (lit "\\P{Basic_Emoji}") (lit "v") == none
#guard checked (lit "[\\d-z]") (lit "u") == none
#guard checked (lit "[z-a]") (lit "v") == none

end Checks.LeafTotal
