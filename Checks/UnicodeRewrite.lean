import Ecma262.RegExp.Reader.Escape.UnicodeRewrite

namespace Checks.UnicodeRewrite
open Ecma262 Ecma262.Grammar Ecma262.RegExp Ecma262.RegExp.Reader
open Ecma262.RegExp.Reader.Respell Ecma262.RegExp.Reader.Respell.Mixed
open Ecma262.RegExp.Reader.UnicodeRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- All five delimiters in one branch. The right side can contain any
accepted syntax avoiding those five code points, including references
to groups whose position matters for the matcher. -/
theorem all_five {source flags : JSString} {tail : Source} {browser : Bool} {tree : Node} {r : Nat}
    (eq : UTF16.stringToCodePoints source = 47 :: 10 :: 13 :: 8232 :: 8233 :: 124 :: tail)
    (clear : Clear tail) (valid : validFlags flags = true)
    (unicode : Unicode flags) (found : (totalParsePattern browser source flags r).val = some tree)
    (compiled : (Executable.compiled ⟨source,flags,tree,browser⟩).isSome = true)
    (size : 6 * source.val.length < 2^53) (budget : Nat) :
    ∃ out, (display ⟨source,flags,tree,browser⟩ budget).map Subtype.val = some out ∧
      UTF16.stringToCodePoints out =
        [92,47,92,110,92,114,92,117,50,48,50,56,92,117,50,48,50,57,124] ++ tail := by
  have h : Fragment source [47,10,13,8232,8233] tail :=
    ⟨eq,by simp [Flat];unfold Simple;exact ⟨by decide,by decide,by decide,by decide,by decide⟩,fun no => no 47 (.head _) (by decide),clear⟩
  have small := Nat.lt_of_le_of_lt (expansion _) size
  exact ⟨escaped source small,
    ((UnicodeRewrite.reader h unicode valid found small budget budget).mp compiled).1,
    text_after h.split clear small⟩

/-- An unescaped slash cannot already have been a valid literal body
even when the suffix is a character class or begins with an escape. -/
theorem bare {slots : Slots} {tail : Source}
    (eq : UTF16.stringToCodePoints slots.source = 47 :: 124 :: tail) :
    ¬EscapePattern slots slots.source := by
  intro h
  have v := UnicodeDisplay.necessary h.2.2.1
  rw [eq] at v
  contradiction

private def units (s : String) : Units :=
  s.toList.flatMap (fun c => UTF16.encode ⟨c.val.toNat,c.valid.elim (by omega) (by omega)⟩)
private def lit (s : String) (h : (units s).length < 2^53 := by decide) : JSString := ⟨units s,h⟩

private def shown (s flags : JSString) (browser : Bool := false) : Option JSString := do
  let t ← (totalParsePattern browser s flags).val
  let result ← display ⟨s,flags,t,browser⟩
  return result.val

-- A common root with several alternatives, repeated names in
-- disjoint branches, references, quantified groups and lookaround.
#guard shown (lit "/|(?<x>a)|(?<x>b)") (lit "du") ==
  some (lit "\\/|(?<x>a)|(?<x>b)")
#guard shown (lit "/|(?<x>[[a]--[b]])\\k<x>") (lit "v") true ==
  some (lit "\\/|(?<x>[[a]--[b]])\\k<x>")
#guard shown (lit "^a/.\r\n$|(?<=x)(b){2}\\1") (lit "iu") ==
  some (lit "^a\\/.\\r\\n$|(?<=x)(b){2}\\1")
#guard shown (lit "😀/x|[\\q{ab|cd}]") (lit "vi") ==
  some (lit "😀\\/x|[\\q{ab|cd}]")
#guard shown ⟨[47,10,13,8232,8233,124,40,97,41],by decide⟩ (lit "v") true ==
  some (lit "\\/\\n\\r\\u2028\\u2029|(a)")
#guard shown ⟨[0xd800,47,124,40,0xdc00,41],by decide⟩ (lit "u") ==
  some ⟨[0xd800,92,47,124,40,0xdc00,41],by decide⟩

end Checks.UnicodeRewrite
