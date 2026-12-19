module

public import Ecma262.Grammar.TokenAudit.FastPunctuation.Search

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! A punctuation specialization of the lexical chart query. Successful
answers carry proofs against the generated grammar, including exclusion
of all longer matches and trivia. A miss requests the ordinary query. -/

namespace Ecma262.Grammar.TokenAudit

open FastPunctuation

private def questionDot (c : Config) (g : Goal) (p : CodePoint) (tail : Source)
    (yes : p = 63 ∧ tail.head? = some 46) : Chart.Lexeme c g (p :: tail) :=
  if d : decimal tail.tail then
    .found [63] tail (by
      obtain ⟨rfl,h⟩ := yes
      cases tail with
      | nil => contradiction
      | cons q qs =>
        obtain rfl : q = 46 := Option.some.inj h
        exact longest_iff.mpr (by simp [show decimal qs = true from d]))
      (.isFalse (by rw [yes.1]; exact Question.keep))
  else
    .found [63,46] tail.tail (by
      obtain ⟨rfl,h⟩ := yes
      cases tail with
      | nil => contradiction
      | cons q qs =>
        obtain rfl : q = 46 := Option.some.inj h
        exact longest_iff.mpr (by simp [show ¬decimal qs = true from d]))
      (.isFalse (by rw [yes.1]; exact Question.keep))

/-- Check a bounded spelling bucket and guards. Division and right-brace
punctuators are offered only in goals admitting them. Comments, decimal
points followed by digits, and any other uncertain start defer to the
ordinary scanner. No input length or suffix comparison is needed. -/
def punctuationFast (c : Config) (g : Goal) (src : Source) : Option (Chart.Lexeme c g src) :=
  match src with
  | [] => none
  | p :: tail =>
    if yes : p = 63 ∧ tail.head? = some 46 then some (questionDot c g p tail yes)
    else
      let n := best (p :: tail) (bucket p)
      if pos : 0 < n then
        if ok : clean g p tail then
          have guard := safe (first pos) ok
          some (.found ((p :: tail).take n) ((p :: tail).drop n)
            (longest guard yes pos) (.isFalse (keep guard)))
        else none
      else none


set_option maxRecDepth 8192 in
/-- In particular, a successful answer is never a chart rejection or a
skipped input element. Its exact suffix is unique by `Longest.unique`. -/
theorem punctuationFast_found {c : Config} {g : Goal} {src : Source}
    {l : Chart.Lexeme c g src} (hit : punctuationFast c g src = some l) :
    ∃ (chunk rest : Source) (step : Longest c g src chunk rest) (keep : ¬trivia c src rest),
      l = .found chunk rest step (.isFalse keep) := by
  cases src with
  | nil => contradiction
  | cons p tail =>
    simp only [punctuationFast] at hit
    split at hit
    · unfold questionDot at hit
      split at hit <;> obtain rfl := Option.some.inj hit <;> exact ⟨_,_,_,_,rfl⟩
    · split at hit
      · split at hit
        · obtain rfl := Option.some.inj hit
          exact ⟨_,_,_,_,rfl⟩
        · cases hit
      · cases hit


section
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def sample (g : Goal) (src : Source) : Option (Source × Source) :=
  match punctuationFast {annexB := true} g src with
  | some (.found x rest _ (.isFalse _)) => some (x,rest)
  | _ => none

example : sample .initial [62,62,62,61,42] = some ([62,62,62,61],[42]) := by decide +kernel
example : sample .initial [63,46,51] = some ([63],[46,51]) := by decide +kernel
example : sample .initial [63,46,97] = some ([63,46],[97]) := by decide +kernel
example : sample .initial [46,46,46,46] = some ([46,46,46],[46]) := by decide +kernel
example : sample .div [47,61,51] = some ([47,61],[51]) := by decide +kernel
example : sample .regexp [47,61,51] = none := by decide +kernel
example : sample .regexp [125,41] = some ([125],[41]) := by decide +kernel
example : sample .divOrTail [125,41] = none := by decide +kernel
example : sample .div [47,42,42,47] = none := by decide +kernel
example : sample .div [47,47,97] = none := by decide +kernel
example : sample .initial [60,33,45,45] = none := by decide +kernel
example : sample .initial [45,45,62] = none := by decide +kernel
example : sample .div [46,51] = none := by decide +kernel

end

end Ecma262.Grammar.TokenAudit
