module

public import Ecma262.RegExp.Reader.Escape.NestedRewriteText

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.NestedRewrite
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {slots : Slots} {source flags : JSString} {tree : Node} {annex : Bool}

/-- Display syntax for nested patterns. This lemma requires a successful
parse but no assumptions about the matcher compiler's domain. -/
theorem candidate (uni : Unicode slots.flags) (valid : validFlags slots.flags = true)
    (parsed : Escape.parses slots slots.source slots.pattern)
    (safe : Direct slots.source) (ne : slots.source.val ≠ [])
    (fits : (slots.source.val.flatMap emit).length < 2^53) :
    CanDisplay slots (escaped slots.source fits) := by
  let k := context slots.annexB slots.flags
  have yes : accepted k.annex k.unicode k.sets true (UTF16.stringToCodePoints slots.source)
      slots.pattern := (accepted_iff uni parsed _ _).mp parsed
  obtain ⟨t,accept,edit⟩ := accepted_write (k := k) rfl safe.input_free yes
  have printed : UTF16.stringToCodePoints (escaped slots.source fits) =
      (UTF16.stringToCodePoints slots.source).flatMap chunk := text_escape true
  refine ⟨?_,t,(accepted_iff uni parsed _ _).mpr (printed.symm ▸ accept),
    edit.aligned (Domain.present uni parsed)⟩
  apply (UnicodeDisplay.literal_iff _ valid).mpr
  · rw [printed]
    exact printable_write (nonempty ne true) safe.points
      (UnicodeDisplay.main_closed (UnicodeDisplay.main_of_unicode uni) parsed)
  · rw [printed]
    obtain ⟨_,d,_⟩ := accept
    exact UnicodeDisplay.closed (c := cfgN k _) k.main d

private theorem untouched (s : JSString) (clear : Clear (UTF16.stringToCodePoints s))
    (fits : (s.val.flatMap emit).length < 2^53) : escaped s fits = s := by
  have same {xs : Source} (ok : Clear xs) : xs.flatMap chunk = xs := by
    induction xs with
    | nil => rfl
    | cons p ps ih =>
      rw [List.flatMap_cons,chunk_same p (ok p (.head _)),ih (fun q m => ok q (.tail _ m))]
      rfl
  have pts : UTF16.stringToCodePoints (escaped s fits) =
      (UTF16.stringToCodePoints s).flatMap chunk := text_escape true
  rw [same clear] at pts
  apply Subtype.ext
  rw [← roundtrip,← roundtrip s,pts]

/-- Exact fresh result of the actual proposal order. If the original
body is legal the first and second candidates coincide. Otherwise
identity would fail lexical recognition and the second candidate wins. -/
theorem selected (uni : Unicode slots.flags) (ok : Ready slots)
    (safe : Direct slots.source) (ne : slots.source.val ≠ [])
    (fits : (slots.source.val.flatMap emit).length < 2^53) (budget : Nat) :
    (display slots budget).map Subtype.val = some (escaped slots.source fits) := by
  by_cases lex : UnicodeDisplay.visible (UTF16.stringToCodePoints slots.source) = true
  · have closed := UnicodeDisplay.main_closed (UnicodeDisplay.main_of_unicode uni) ok.parsed
    rw [untouched _ (admitted safe.points closed lex)]
    exact (UnicodeDisplay.unchanged (UnicodeDisplay.main_of_unicode uni) ok budget none).mpr ⟨lex,.inl rfl⟩
  have no : ¬ Escape.literal slots.source slots.flags := fun h => lex (UnicodeDisplay.necessary h)
  have order : ∃ tail, candidates slots.source none = slots.source :: escaped slots.source fits :: tail := by
    have non : slots.source.val.isEmpty = false := by simp [ne]
    rw [candidates,pointwise,non,safe.proposal]
    simp only [Bool.false_eq_true,↓reduceIte,List.filterMap_cons]
    rw [fromUnits,dite_eq_left fits]
    exact ⟨_,rfl⟩
  obtain ⟨_,position⟩ := order
  have pass := candidate uni ok.flags ok.parsed safe ne fits
  exact display_iff.mpr (.inl (displayOrCompact_of_display (pick_second ok position no pass budget)))

end Ecma262.RegExp.Reader.NestedRewrite
