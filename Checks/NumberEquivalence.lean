import Ecma262.Grammar.StringNumeric.NumberEquivalence

namespace Checks.NumberEquivalence
open Ecma262 Ecma262.Grammar Ecma262.Grammar.StringNumeric

set_option maxRecDepth 8192
set_option exponentiation.threshold 2200
set_option maxHeartbeats 1600000

variable (choice : NumericText.Choice)

theorem number_deterministic (p q : RuntimeParse .StringNumericLiteral s) :
    stringNumericValue choice (root p) = stringNumericValue choice (root q) :=
  (number_sound choice p).1.trans (number_sound choice q).1.symm

theorem parse_independent (a b : NumericText.Choice) (s : JSString) :
    NumericText.stringToNumber a s = .nan ↔ NumericText.stringToNumber b s = .nan :=
  (number_failure_iff a s).trans (number_failure_iff b s).symm

example : StringToNumber choice ⟨[65279,45,46,49,69,43,49,8192],by decide⟩
    Number.one.unaryMinus := by
  apply (number_iff _ _ _).mpr
  change (DecimalMV.round choice ⟨[49],0⟩).unaryMinus = _
  rw [DecimalMV.round_short choice _ (by simp [DecimalMV.Valid]) (by decide)]
  rfl

example : StringToNumber choice ⟨[43,49,46,101,45,48],by decide⟩
    Number.one := by
  apply (number_iff _ _ _).mpr
  change DecimalMV.round choice ⟨[49],0⟩ = _
  rw [DecimalMV.round_short choice _ (by simp [DecimalMV.Valid]) (by decide)]
  rfl

example : StringToNumber choice ⟨[45,49,46,50,101,45,57,57,57],by decide⟩
    Number.negZero := (number_iff _ _ _).mpr rfl

example : StringToNumber choice ⟨[49,101,57,57,57],by decide⟩
    (.inf false) := (number_iff _ _ _).mpr rfl

example : StringToNumber choice ⟨[45,73,110,102,105,110,105,116,121],by decide⟩
    (.inf true) := (number_iff _ _ _).mpr rfl

example : StringToNumber choice ⟨[48,111,49],by decide⟩
    (Number.ofInt 1) := (number_iff _ _ _).mpr rfl

example : ¬ Nonempty (RuntimeParse .StringNumericLiteral ⟨[46,101,49],by decide⟩) :=
  (number_failure_iff (fun _ _ => false) _).mp rfl

example : ¬ Nonempty (RuntimeParse .StringNumericLiteral ⟨[49,46,69,45],by decide⟩) :=
  (number_failure_iff (fun _ _ => false) _).mp rfl

example : ¬ Nonempty (RuntimeParse .StringNumericLiteral ⟨[45,48,88,65],by decide⟩) :=
  (number_failure_iff (fun _ _ => false) _).mp rfl

example : ¬ Nonempty (RuntimeParse .StringNumericLiteral ⟨[48,95,49],by decide⟩) :=
  (number_failure_iff (fun _ _ => false) _).mp rfl

example : ¬ Nonempty (RuntimeParse .StringNumericLiteral ⟨[49,56320],by decide⟩) :=
  (number_failure_iff (fun _ _ => false) _).mp rfl

end Checks.NumberEquivalence
