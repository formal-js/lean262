import Ecma262.Runtime.LiteralBounds.Pattern
import Ecma262.Runtime.LiteralBounds.Repeated
import Checks.Template

namespace Checks.LiteralBounds
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.LiteralBounds

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {δ : Dispatch} {h h' : Heap} {r : Realm} {site : TemplateSite}

theorem escaped_undefined :
    templateStrings (Checks.Template.literal true Checks.Template.invalid) false =
      some [none] ∧
    templateStrings (Checks.Template.literal true Checks.Template.invalid) true =
      some [some (lit "\\x")] :=
  paired_lists Checks.Template.invalid_cooked_preserves_raw

/-- Supplementary characters occupy two units. Two adjacent source
surrogates have the same encoded units but a distinct source length. -/
theorem widths :
    width [0x10000] = 2 ∧ width [0xD800,0xDC00] = 2 ∧
    width [0xD800,0x10000,0xDC00] = 4 ∧
    Template.rawUnits [13,10,13,0x10000] = [10,10,0xD800,0xDC00] := by decide

theorem maximum_flags :
    RegExp.literalFlagsValid [100,103,105,109,115,117,118,121] = true ∧
    width [100,103,105,109,115,117,118,121] = 8 := by decide

/-- A sequence consisting entirely of supplementary characters reaches
the String limit after half as many source code points. -/
theorem exact_transition (n : Nat) :
    (∃ s, fromUnits ((Pattern.points n).flatMap UTF16.encode) = some s) ↔ n < 2^52 := by
  rw [encode_iff,Pattern.encoded]
  omega

/-- An actual lexical RegularExpressionLiteral whose Unicode pattern
passes the Pattern grammar, priority conditions and early errors, but
whose evaluation cannot construct the specified pattern String. -/
theorem long_regexp (r : Realm) (n : Nat) (large : 2^52 ≤ n + 1) :
    ∃ d : Parse {} .RegularExpressionLiteral [] (input (Pattern.source n)),
      RegExp.isValidRegularExpressionLiteral false (root d) ∧
      regExpEvaluation r (root d) = required none := by
  obtain ⟨d,read,valid⟩ := Pattern.literal n
  exact ⟨d,valid,regExpEvaluation_overflow r read (by rw [Pattern.encoded]; omega)⟩

theorem regexp_boundary (r : Realm) :
    ∃ n, (Pattern.source n).length < 2^53 ∧ width (Pattern.points (n+1)) = 2^53 ∧
      ∃ d : Parse {} .RegularExpressionLiteral [] (input (Pattern.source n)),
        RegExp.isValidRegularExpressionLiteral false (root d) ∧
        regExpEvaluation r (root d) = required none := by
  suffices ∀ n, n + 1 = 2^52 → (Pattern.source n).length < 2^53 ∧
      width (Pattern.points (n+1)) = 2^53 ∧
      ∃ d : Parse {} .RegularExpressionLiteral [] (input (Pattern.source n)),
        RegExp.isValidRegularExpressionLiteral false (root d) ∧
        regExpEvaluation r (root d) = required none from
    ⟨2^52-1,this _ (by decide)⟩
  intro n eq
  refine ⟨?_,?_,long_regexp r n (by omega)⟩
  · simp only [Pattern.source,List.length_append,Pattern.length,List.length_cons,List.length_nil]
    omega
  · rw [Pattern.encoded]; omega

open Repeated

/-- An overlong cooked string is not a NotEscapeSequence. There is no
syntax error, and the value is unavailable when evaluation demands it. -/
theorem long_template (r : Realm) (n : Nat) (large : 2^52 ≤ n+1) :
    ∃ d : Parse {} .TemplateLiteral (params false) [token (copies [0x10000] (n+1))],
      validTemplate (root d) = true ∧
      LiteralBounds.templateEvaluation r (root d) [] = required none := by
  obtain ⟨d,t,only,valid,_,_,v⟩ := literal astral n false
  have big : 2^53 ≤ (copies ([0xD800,0xDC00] : Units) (n+1)).length := by
    rw [length_copies,List.length_cons,List.length_cons,List.length_nil]; omega
  exact ⟨d,valid,by simp only [LiteralBounds.templateEvaluation,only,untagged,cooked_overflow v big]⟩

/-- Unlike a tag, an untagged template never needs its raw string.
An arbitrary number of source line continuations cooks to the empty string. -/
theorem raw_only (r : Realm) (n : Nat) (large : 2^52 ≤ n+1) :
    ∃ d : Parse {} .TemplateLiteral (params false) [token (copies [92,10] (n+1))],
      validTemplate (root d) = true ∧ templateParts (root d) = none ∧
      templateStrings (root d) true = none ∧
      templateStrings (root d) false = some [some JSString.empty] ∧
      LiteralBounds.templateEvaluation r (root d) [] = .done (.value (.string JSString.empty)) := by
  obtain ⟨d,t,only,valid,escape,raw,v⟩ := literal continuation n false
  have empty : copies ([] : Units) (n+1) = [] := by
    apply List.eq_nil_of_length_eq_zero
    simp [length_copies]
  have value : tv t = some JSString.empty := by rw [tv,v,empty]; rfl
  have tooLong : ¬(Template.rawUnits (copies [92,10] (n+1))).length < 2^53 := by
    rw [raw_continuation]; omega
  have noRaw : trv t = none := by simp [trv,raw,fromUnits,tooLong]
  refine ⟨d,valid,?_,?_,?_,untagged_single only escape value⟩
  · simp [templateParts,only,templatePart,noRaw]
  · simp [templateStrings,only,templateString,noRaw]
  · simp [templateStrings,only,templateString,escape,value]

theorem raw_tagged (n : Nat) (large : 2^52 ≤ n+1)
    (miss : h.templates r.identity site = none) (out : Outcome ObjectId) :
    ∃ d : Parse {} .TemplateLiteral (params true) [token (copies [92,10] (n+1))],
      validTemplate (root d) = true ∧
      ¬Runs δ h (LiteralBounds.getTemplateObject r site (root d)) h' out := by
  obtain ⟨d,t,only,valid,_,raw,_⟩ := literal continuation n true
  exact ⟨d,valid,tagged_raw_overflow miss (by simp [only]) raw (by rw [raw_continuation]; omega)⟩

end Checks.LiteralBounds
