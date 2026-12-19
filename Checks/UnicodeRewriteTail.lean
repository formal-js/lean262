import Ecma262.RegExp.Reader.Escape.UnicodeRewriteTail

namespace Checks.UnicodeRewriteTail
open Ecma262 Ecma262.Grammar Ecma262.RegExp Ecma262.RegExp.Reader
open Ecma262.RegExp.Reader.Respell Ecma262.RegExp.Reader.UnicodeRewrite

/-- The only slash rewritten in this /u example is the one in the
first alternative. The class slash and escaped slash retain their
spelling, order and capture paths for every disjoint continuation. -/
theorem first_branch {slots : Slots} {suffix : Source}
    (uni : Unicode slots.flags) (ok : Ready slots)
    (eq : UTF16.stringToCodePoints slots.source =
      [47,124,91,47,93,92,47,124] ++ suffix)
    (clear : UnicodeDisplay.good .outside (suffix.map Fin.val))
    (size : 6 * slots.source.val.length < 2^53) (b : Nat) :
    ∃ out, (display slots b).map Subtype.val = some out ∧
      UTF16.stringToCodePoints out = [92,47,124,91,47,93,92,47,124] ++ suffix ∧
      EscapePattern slots out := by
  have h : Tail.Admitted slots.source [47] (91 :: 47 :: 93 :: 92 :: 47 :: 124 :: suffix) :=
    ⟨eq,by simp [Flat];unfold Mixed.Simple;decide,fun no => no 47 (.head _) (by decide),clear⟩
  have fit := Nat.lt_of_le_of_lt (Tail.bound false _) size
  obtain ⟨output,pass⟩ := Tail.candidate h uni ok.parsed ok.flags fit
  exact ⟨_,Tail.selected h uni ok fit b,output,pass.sound ok⟩

private def units (s : String) : Units :=
  s.toList.flatMap (fun c => UTF16.encode ⟨c.val.toNat,c.valid.elim (by omega) (by omega)⟩)

private def lit (s : String) (h : (units s).length < 2^53 := by decide) : JSString := ⟨units s,h⟩

private def shown (s flags : JSString) (browser : Bool := false) : Option JSString := do
  let t ← (totalParsePattern browser s flags).val
  let result ← display ⟨s,flags,t,browser⟩
  return result.val

#guard shown (lit "/|[/]\\/|(?<x>[/])\\k<x>") (lit "u") ==
  some (lit "\\/|[/]\\/|(?<x>[/])\\k<x>")
#guard shown (lit "a\r/|[\\/]\\/") (lit "vi") true ==
  some (lit "a\\r\\/|[\\/]\\/")
#guard shown (lit "a\n/|(?=\\/)\\/") (lit "du") ==
  some (lit "a\\n\\/|(?=\\/)\\/")
#guard shown ⟨[0xd800,47,124,0xdc00,91,47,93],by decide⟩ (lit "u") ==
  some ⟨[0xd800,92,47,124,0xdc00,91,47,93],by decide⟩

end Checks.UnicodeRewriteTail
