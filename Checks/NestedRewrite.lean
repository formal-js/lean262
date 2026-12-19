import Ecma262.RegExp.Reader.Escape.NestedRewrite

namespace Checks.NestedRewrite
open Ecma262 Ecma262.Grammar Ecma262.RegExp Ecma262.RegExp.Reader
open Ecma262.RegExp.Reader.Respell Ecma262.RegExp.Reader.Respell.Mixed
open Ecma262.RegExp.Reader.NestedRewrite Ecma262.RegExp.Reader.UnicodeRewrite

/-- The user of this corollary supplies only the input constraints and
a parser result. The input length estimate below discharges the exact
limit, including the worst case of every unit becoming a six-unit
escape. The stronger theorem accepts the exact bound. -/
theorem nonempty {source flags : JSString} {tree : Node} {annex : Bool} {budget : Nat}
    (u : Unicode flags) (valid : validFlags flags = true)
    (found : (totalParsePattern annex source flags budget).val = some tree)
    (safe : Direct source) (ne : source.val ≠ []) (small : 6 * source.val.length < 2^53)
    (fresh again : Nat) :
    let slots : Slots := ⟨source,flags,tree,annex⟩
    ∃ out, UTF16.stringToCodePoints out = (UTF16.stringToCodePoints source).flatMap chunk ∧
      EscapePattern slots out ∧ (display slots fresh).map Subtype.val = some out ∧
      (display slots again (some out)).map Subtype.val = some out ∧
      ∃ t, Escape.parses slots out t ∧ captureNames tree = captureNames t ∧
        ∀ s i, (Executable.run slots s i).map Subtype.val =
          (Executable.run {slots with source := out, pattern := t} s i).map Subtype.val := by
  have fits := Nat.lt_of_le_of_lt (expansion _) small
  have result := total u valid found safe fits fresh again
  simp only [spellingFor,ite_eq_right ne] at result
  exact ⟨escaped source fits,text_escape true,result.2⟩

private def units (s : String) : Units :=
  s.toList.flatMap (fun c => UTF16.encode ⟨c.val.toNat,c.valid.elim (by omega) (by omega)⟩)
private def lit (s : String) (h : (units s).length < 2^53 := by decide) : JSString := ⟨units s,h⟩

private def shown (s flags : JSString) (browser : Bool := false) : Option JSString := do
  let t ← (totalParsePattern browser s flags).val
  let result ← display ⟨s,flags,t,browser⟩
  return result.val

#guard shown (lit "(?<id>/+)|(?<id>\r*)") (lit "du") ==
  some (lit "(?<id>\\/+)|(?<id>\\r*)")
#guard shown (lit "(?<=/)(a\n){2,4}?(?=b/)") (lit "vi") true ==
  some (lit "(?<=\\/)(a\\n){2,4}?(?=b\\/)")
#guard shown (lit "(?i-m:(^/|😀.\r\n)$)") (lit "u") ==
  some (lit "(?i-m:(^\\/|😀.\\r\\n)$)")
#guard shown ⟨[40,0xd800,47,8232,124,0xdc00,8233,41,43],by decide⟩ (lit "v") true ==
  some ⟨[40,0xd800,92,47,92,117,50,48,50,56,124,0xdc00,92,117,50,48,50,57,41,43],by decide⟩
#guard shown (lit "") (lit "v") == some (lit "(?:)")

end Checks.NestedRewrite
