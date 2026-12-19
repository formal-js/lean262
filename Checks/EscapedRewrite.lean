import Ecma262.RegExp.Reader.Escape.EscapedRewrite

namespace Checks.EscapedRewrite
open Ecma262 Ecma262.Grammar Ecma262.RegExp Ecma262.RegExp.Reader
open Ecma262.RegExp.Reader.Respell Ecma262.RegExp.Reader.Respell.Mixed
open Ecma262.RegExp.Reader.EscapedRewrite Ecma262.RegExp.Reader.UnicodeRewrite

/-- No condition on slash, group, class or escape positions for inputs
without line breaks. The exact theorem allows breaks outside classes
and tests the length of the actual proposal. -/
theorem slash_only {source flags : JSString} {tree : Node} {annex : Bool} {budget : Nat}
    (u : Unicode flags) (valid : validFlags flags = true)
    (found : (totalParsePattern annex source flags budget).val = some tree)
    (ok : NoBreak ((UTF16.stringToCodePoints source).map Fin.val))
    (small : 6 * source.val.length < 2^53) (fresh again : Nat) :
    let slots : Slots := ⟨source,flags,tree,annex⟩
    (Executable.compiled slots).isSome = true ↔
      ∃ out, EscapePattern slots out ∧ (display slots fresh).map Subtype.val = some out ∧
        (display slots again (some out)).map Subtype.val = some out ∧
        ∃ t, Escape.parses slots out t ∧ captureNames tree = captureNames t ∧
          ∀ s i, (Executable.run slots s i).map Subtype.val =
            (Executable.run {slots with source := out, pattern := t} s i).map Subtype.val := by
  have clean := of_between u (UnicodeDisplay.read found) (Between.noBreak ok)
  have fits := Nat.lt_of_le_of_lt (Tail.bound false _) small
  have iff := EscapedRewrite.reader u valid found clean fits fresh again
  refine ⟨fun h => ⟨_,iff.mp h⟩,?_⟩
  rintro ⟨_,cert,_⟩
  have defn := congrArg Option.isSome (Executable.compiled_eq ⟨source,flags,tree,annex⟩)
  rw [Option.isSome_map] at defn
  exact defn.trans (Option.isSome_iff_exists.mpr (Ready.necessary cert).compiled)

private def units (s : String) : Units :=
  s.toList.flatMap (fun c => UTF16.encode ⟨c.val.toNat,c.valid.elim (by omega) (by omega)⟩)
private def lit (s : String) (h : (units s).length < 2^53 := by decide) : JSString := ⟨units s,h⟩

private def shown (s flags : JSString) (browser : Bool := false) : Option JSString := do
  let t ← (totalParsePattern browser s flags).val
  let result ← display ⟨s,flags,t,browser⟩
  return result.val

-- An inserted lower-case u escape after a lead-surrogate escape does
-- not become the trail half of a higher-priority production.
#guard shown (lit "(\\uD800\u2028|\\uD800\\uDC00/)") (lit "u") ==
  some (lit "(\\uD800\\u2028|\\uD800\\uDC00\\/)")
#guard shown (lit "(?<x>\\d/+)\\k<x>\n") (lit "dv") true ==
  some (lit "(?<x>\\d\\/+)\\k<x>\\n")
#guard shown (lit "(a)\\1/\\0\r") (lit "u") ==
  some (lit "(a)\\1\\/\\0\\r")
#guard shown (lit "[/\\]]/\\/") (lit "u") ==
  some (lit "[/\\]]\\/\\/")
#guard shown (lit "[[a]&&[b]]/\\s\n") (lit "v") ==
  some (lit "[[a]&&[b]]\\/\\s\\n")
#guard shown (lit "[a]\n[b]/") (lit "v") ==
  some (lit "[a]\\n[b]\\/")

end Checks.EscapedRewrite
