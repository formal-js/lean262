module

public import Ecma262.RegExp.Reader.Escape.UnicodeDisplayCriterion

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.UnicodeDisplay
open Grammar

private theorem high (s : State) {n : Nat} (large : 127 < n) : advance s n = advance s 128 := by
  have h42 : n ≠ 42 := by omega
  have h91 : n ≠ 91 := by omega
  have h92 : n ≠ 92 := by omega
  have h93 : n ≠ 93 := by omega
  cases s <;> simp [advance]

/-- Combining a UTF-16 pair does not change the final structural
state, even with a pending escape. Neither unit is an ASCII delimiter,
and neither is the decoded supplementary point. -/
theorem walk_scan (s : State) (xs : Units) :
    walk s (((UTF16.scan xs).map UTF16.Read.point).map Fin.val) =
      walk s ((xs.map UTF16.single).map Fin.val) := by
  induction xs using UTF16.scan.induct generalizing s with
  | case1 | case2 => rfl
  | case3 u v xs both ih =>
    rw [UTF16.scan,dite_eq_left both]
    change walk (advance s (UTF16.pair u v both).val) _ =
      walk (advance (advance s u.val) v.val) _
    have hu : 127 < u.val := by unfold UTF16.lead at both; omega
    have hv : 127 < v.val := by unfold UTF16.trail at both; omega
    have hp : 127 < (UTF16.pair u v both).val := by unfold UTF16.pair; simp; omega
    rw [ih,high _ hp,high _ hu,high _ hv]
    cases s <;> rfl
  | case4 u v xs no ih =>
    rw [UTF16.scan,dite_eq_right no]
    exact ih (advance s u.val)

theorem closed_text (s : JSString) (uni : Bool) :
    Closed (text s uni) ↔ Closed (UTF16.stringToCodePoints s) := by
  cases uni
  · unfold Closed
    rw [UTF16.stringToCodePoints,walk_scan];rfl
  · rfl

def Main (slots : Slots) : Prop :=
  (slots.annexB && !(slots.flags.val.contains 117 || slots.flags.val.contains 118)) = false

theorem main_of_unicode {slots : Slots}
    (unicode : (slots.flags.val.contains 117 || slots.flags.val.contains 118) = true) :
    Main slots := by rw [Main,unicode];simp

/-- Includes both Unicode goals with either setting of Annex B,
and also the main BMP grammar. -/
theorem main_closed {slots : Slots} (main : Main slots)
    (ok : Escape.parses slots slots.source slots.pattern) :
    Closed (UTF16.stringToCodePoints slots.source) :=
  (closed_text slots.source _).mp (closed_success main ok)

end Ecma262.RegExp.Reader.UnicodeDisplay
