import Ecma262.RegExp.Reader.Escape.LeafRewrite

namespace Checks.LeafRewrite
open Ecma262 Ecma262.Grammar Ecma262.RegExp Ecma262.RegExp.Reader
open Ecma262.RegExp.Reader.Respell Ecma262.RegExp.Reader.Respell.Mixed
open Ecma262.RegExp.Reader.Leaf Ecma262.RegExp.Reader.UnicodeRewrite

/-- Arbitrary accepted source and arbitrary budgets, with no hypotheses
about early errors, the compiler or escaped-text reparsing. -/
theorem accepted {source flags : JSString} {tree : Node} {annex : Bool} {budget : Nat}
    (u : Unicode flags) (valid : validFlags flags = true)
    (found : (totalParsePattern annex source flags budget).val = some tree)
    (syntaxOK : intrinsic tree = true) (small : 6 * source.val.length < 2^53) (fresh again : Nat) :
    let slots : Slots := ⟨source,flags,tree,annex⟩
    (Executable.compiled slots).isSome = true ∧
      ∃ out, EscapePattern slots out ∧ (display slots fresh).map Subtype.val = some out ∧
        (display slots again (some out)).map Subtype.val = some out := by
  have fits := Nat.lt_of_le_of_lt (Tail.bound false _) small
  obtain ⟨defined,cert,selected,reused,_⟩ := Leaf.total u valid found syntaxOK fits fresh again
  exact ⟨defined,_,cert,selected,reused⟩

private def units (s : String) : Units :=
  s.toList.flatMap (fun c => UTF16.encode ⟨c.val.toNat,c.valid.elim (by omega) (by omega)⟩)
private def lit (s : String) (h : (units s).length < 2^53 := by decide) : JSString := ⟨units s,h⟩

private def checked (s flags : JSString) (browser : Bool := false) : Option JSString := do
  let t ← (totalParsePattern browser s flags).val
  guard (intrinsic t)
  let slots : Slots := ⟨s,flags,t,browser⟩
  guard (Executable.compiled slots).isSome
  let out ← display slots
  return out.val

#guard checked (lit "(?i:\\k<x>/)(?<x>\\s|\\d|\\w)+") (lit "u") ==
  some (lit "(?i:\\k<x>\\/)(?<x>\\s|\\d|\\w)+")
#guard checked (lit "(?<x>a)|(?<x>b)\\k<x>\\2\n") (lit "dv") true ==
  some (lit "(?<x>a)|(?<x>b)\\k<x>\\2\\n")
#guard checked (lit "\\x0a/\\u{000010FFFF}\\uD800\u2029") (lit "u") ==
  some (lit "\\x0a\\/\\u{000010FFFF}\\uD800\\u2029")
#guard checked (lit "(?<=\\cZ\\uDBFF\\uDFFF)\\0\r\\/") (lit "v") ==
  some (lit "(?<=\\cZ\\uDBFF\\uDFFF)\\0\\r\\/")
#guard checked (lit "\\u{110000}/") (lit "u") == none
#guard checked (lit "\\1/") (lit "v") == none
#guard checked (lit "(?<x>a)\\k<y>/") (lit "u") == none

end Checks.LeafRewrite
