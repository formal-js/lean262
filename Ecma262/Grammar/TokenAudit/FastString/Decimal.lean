module

public import Ecma262.Grammar.TokenAudit.FastString.Octal

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TokenAudit.FastString
open TriviaAudit (Reads seq)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {c : Config} {p q a b : CodePoint} {src rest : Source}

private theorem lookahead :
    (¬NextDecimal rest ∨ EightNine rest) ↔ nextOct rest = false := by
  cases rest
  · simp [NextDecimal,nextOct]
  · simp [NextDecimal,nextOct,oct,OctalDigit,EightNine,nonOctal,DecimalDigit]
    omega

theorem decimal (quote : Quote q) (num : [p.val] ∈ DecimalDigit) :
    lexical c (charNT q) (92::p::src) rest ↔
      (src = rest ∧ (oct p = false ∨ nextOct rest = false)) ∨
      (oct p ∧ lexical c .OctalDigit src rest ∧ (low p = false ∨ nextOct rest = false)) ∨
      (low p ∧ ∃ mid, lexical c .OctalDigit src mid ∧ lexical c .OctalDigit mid rest) := by
  have no : ParseFailure.Closed c [.HexEscapeSequence,.UnicodeEscapeSequence] p := by
    change (((120 != p.val) && true) && (((117 != p.val) && ((117 != p.val) && true)) && true))
    simp [DecimalDigit] at num; simp; omega
  have non : lexical c .NonOctalDecimalEscapeSequence (p::src) rest ↔ nonOctal p ∧ src = rest :=
    singleton_table rfl rfl
  rw [special quote (List.mem_append.mpr (.inr num)),or_iff_left (ParseFailure.Closed.noLexical no (by decide)),
    or_iff_left (ParseFailure.Closed.noLexical no (by decide)),non,legacy,nullCase]
  obtain ⟨o,l,h,f⟩ := digit_classes num
  have dec := lookahead (rest := rest)
  grind only

private theorem required (d : lexical c .OctalDigit src rest) : nextOct src = true := by
  cases src
  · obtain ⟨xs,eq,h⟩ := (TokenAudit.fixed (table := OctalDigit) rfl).mp d
    cases xs
    · contradiction
    · contradiction
  · exact (oct_digit.mp d).1

/-- Number of additional code points after the first decimal digit.
The second is consumed only if both are octal, the third only after
a 0–3 leading digit. This counts legacy lexical forms independently
of the later strict-mode early errors. -/
def decimalWidth (p : CodePoint) (src : Source) : Nat :=
  if oct p && nextOct src then
    if low p && nextOct src.tail then 2 else 1
  else 0

theorem decimal_width (quote : Quote q) (num : [p.val] ∈ DecimalDigit) :
    Width c q p src (decimalWidth p src) := by
  have lowOct : low p → oct p := fun h => ((digit_classes num).2.1.mp h).1
  rw [decimalWidth]
  split
  · rename_i yes
    obtain ⟨o,h⟩ := Bool.and_eq_true_iff.mp yes
    cases src with
    | nil => contradiction
    | cons a tail =>
      have ha : oct a := h
      split
      · rename_i both
        obtain ⟨l,b⟩ := Bool.and_eq_true_iff.mp both
        cases tail with
        | nil => contradiction
        | cons d more =>
          have hd : oct d := b
          refine ⟨[a,d],more,rfl,rfl,fun r => ?_⟩
          rw [decimal quote num]
          constructor
          · rintro (⟨rfl,no⟩|⟨_,step,no⟩|⟨_,_,step,last⟩)
            · simp [o,h] at no
            · obtain ⟨_,rfl⟩ := oct_digit.mp step
              simp [l,nextOct,hd] at no
            · obtain ⟨_,rfl⟩ := oct_digit.mp step
              exact (oct_digit.mp last).2
          · rintro rfl
            exact .inr (.inr ⟨l,_,oct_digit.mpr ⟨ha,rfl⟩,oct_digit.mpr ⟨hd,rfl⟩⟩)
      · rename_i notBoth
        have endNow : low p = false ∨ nextOct tail = false := by
          simp at notBoth; grind only
        refine ⟨[a],tail,rfl,rfl,fun r => ?_⟩
        rw [decimal quote num]
        constructor
        · rintro (⟨rfl,no⟩|⟨_,step,_⟩|⟨l,_,step,last⟩)
          · simp [o,h] at no
          · exact (oct_digit.mp step).2
          · obtain ⟨_,rfl⟩ := oct_digit.mp step
            simp [l,required last] at endNow
        · rintro rfl;exact .inr (.inl ⟨o,oct_digit.mpr ⟨ha,rfl⟩,endNow⟩)
  · rename_i no
    have stop : oct p = false ∨ nextOct src = false := by simp at no; grind only
    refine ⟨[],src,rfl,rfl,fun r => ?_⟩
    rw [decimal quote num]
    constructor
    · rintro (⟨eq,_⟩|⟨o,step,_⟩|⟨l,_,step,_⟩)
      · exact eq
      · simp [o,required step] at stop
      · simp [lowOct l,required step] at stop
    · rintro rfl;exact .inl ⟨rfl,stop⟩

end Ecma262.Grammar.TokenAudit.FastString
