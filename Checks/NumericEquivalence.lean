import Ecma262.Grammar.StringNumeric.Equivalence

namespace Checks.NumericEquivalence
open Ecma262 Ecma262.Grammar Ecma262.Grammar.StringNumeric

theorem bigint_deterministic (p q : RuntimeParse .StringIntegerLiteral s) :
    stringIntegerMV (root p) = stringIntegerMV (root q) := by
  obtain ⟨_,mv,read⟩ := bigint_sound p
  obtain ⟨_,mv',read'⟩ := bigint_sound q
  exact mv.trans (read.symm.trans (read'.trans mv'.symm))

example : StringToBigInt ⟨[65279,9,45,48,48,52,50,8232,8193],by decide⟩ (some (-42)) :=
  (bigint_iff _ _).mpr (by decide)

example : StringToBigInt ⟨[48,88,97,70],by decide⟩ (some 175) :=
  (bigint_iff _ _).mpr (by decide)

example : StringToBigInt ⟨[48,98,49,48,49],by decide⟩ (some 5) :=
  (bigint_iff _ _).mpr (by decide)

example : StringToBigInt ⟨[48,79,55,54],by decide⟩ (some 62) :=
  (bigint_iff _ _).mpr (by decide)

example : StringToBigInt ⟨[12288,65279,10,13,8233],by decide⟩ (some 0) :=
  (bigint_iff _ _).mpr (by decide)

example : ¬ Nonempty (RuntimeParse .StringIntegerLiteral ⟨[45,48,120,65],by decide⟩) :=
  (bigint_failure_iff _).mp (by decide)

example : ¬ Nonempty (RuntimeParse .StringIntegerLiteral ⟨[49,95,48],by decide⟩) :=
  (bigint_failure_iff _).mp (by decide)

example : ¬ Nonempty (RuntimeParse .StringIntegerLiteral ⟨[55296,56320],by decide⟩) :=
  (bigint_failure_iff _).mp (by decide)

example : ¬ Nonempty (RuntimeParse .StringIntegerLiteral ⟨[55296],by decide⟩) :=
  (bigint_failure_iff _).mp (by decide)

end Checks.NumericEquivalence
