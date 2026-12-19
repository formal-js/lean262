import Ecma262.RegExp.Reader.Escape.ClassRewrite

namespace Checks.ClassRewrite
open Ecma262 Ecma262.Grammar Ecma262.RegExp Ecma262.RegExp.Reader
open Ecma262.RegExp.Reader.Respell Ecma262.RegExp.Reader.Respell.Mixed
open Ecma262.RegExp.Reader.Leaf Ecma262.RegExp.Reader.UnicodeRewrite
open Ecma262.RegExp.Reader.EscapedRewrite

/-- Every successful Unicode parse below this uniform length bound
has a stable, capture- and behavior-preserving display. -/
theorem displayable {source flags : JSString} {tree : Node} {annex : Bool} {budget : Nat}
    (u : Unicode flags) (valid : validFlags flags = true)
    (found : (totalParsePattern annex source flags budget).val = some tree)
    (small : 6 * source.val.length < 2^53) (fresh again : Nat) :
    let slots : Slots := ⟨source,flags,tree,annex⟩
    ∃ out, EscapePattern slots out ∧ (display slots fresh).map Subtype.val = some out ∧
      (display slots again (some out)).map Subtype.val = some out ∧
      ∃ t, Escape.parses slots out t ∧ captureNames tree = captureNames t ∧
        ∀ s i, (Executable.run slots s i).map Subtype.val =
          (Executable.run {slots with source := out, pattern := t} s i).map Subtype.val := by
  have fits := Nat.lt_of_le_of_lt (Tail.bound false _) small
  exact ⟨_,(ClassRewrite.all_display u valid found fits fresh again).2⟩

private def units (s : String) : Units :=
  s.toList.flatMap (fun c => UTF16.encode ⟨c.val.toNat,c.valid.elim (by omega) (by omega)⟩)
private def lit (s : String) (h : (units s).length < 2^53 := by decide) : JSString := ⟨units s,h⟩

private def checked (s flags : JSString) (browser : Bool := false) : Option JSString := do
  let t ← (totalParsePattern browser s flags).val
  guard (!classesClean t)
  let slots : Slots := ⟨s,flags,t,browser⟩
  guard (Executable.compiled slots).isSome
  let out ← display slots
  return out.val

/- Each sample exercises the old theorem's omitted case, with the
exclusion itself checked above. The bounds and grammar proofs in the
main theorem are independent of these examples. -/
#guard checked (lit "[\n-\r/]/") (lit "u") == some (lit "[\\n-\\r/]\\/")
#guard checked (lit "[^\u2028\u2029]/[\r]") (lit "iu") true ==
  some (lit "[^\\u2028\\u2029]\\/[\\r]")
#guard checked (lit "[\\uD800\n\\uDC00]") (lit "u") ==
  some (lit "[\\uD800\\n\\uDC00]")
#guard checked (lit "(?<x>[\n/]+)|(?<x>[a\r])\\k<x>") (lit "u") ==
  some (lit "(?<x>[\\n/]+)|(?<x>[a\\r])\\k<x>")
#guard checked (lit "[[a\n][^\r]\u2029]/") (lit "v") true ==
  some (lit "[[a\\n][^\\r]\\u2029]\\/")
#guard checked (lit "[[\\q{a\nb||\r}]--[c]]/") (lit "v") ==
  some (lit "[[\\q{a\\nb||\\r}]--[c]]\\/")
#guard checked (lit "[[\n-\r]&&[\\p{White_Space}]]") (lit "v") ==
  some (lit "[[\\n-\\r]&&[\\p{White_Space}]]")
#guard checked ⟨[91,0xD800,10,0xDC00,93],by decide⟩ (lit "v") ==
  some ⟨[91,0xD800,92,110,0xDC00,93],by decide⟩

end Checks.ClassRewrite
