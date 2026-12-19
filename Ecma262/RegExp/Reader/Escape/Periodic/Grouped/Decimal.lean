module

public import Ecma262.RegExp.Reader.Escape.Periodic.Base
public import Ecma262.RegExp.Reader.Escape.Mixed.Sequence

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Periodic.Grouped
open Grammar PatternGrammar Mixed Mixed.Context
open Slashes (Digit Decimal braces numeral numeral_ok)
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {k : Context} {p : CodePoint} {ds : Source}

private theorem one_digit (h : Digit p) :
    Single k baseEnv .DecimalDigit [] [p] [.terminal (input [p])] := by
  refine wrap [.chars [p.val]] ?_ (by decide) (termChars [p])
  change _ ∈ rulesDecimalDigit
  simp [rulesDecimalDigit]
  unfold Digit at h
  omega

private theorem decimal_digits (d : Decimal ds) (a : List Argument)
    (off : bindArgs k.cfg baseEnv a = baseEnv) :
    ∃ ns, Clean k (basic .DecimalDigits ds ns) ∧ Single k baseEnv .DecimalDigits a ds ns := by
  induction d generalizing a with
  | @one p ok =>
    refine ⟨[basic .DecimalDigit [p] [.terminal (input [p])]],⟨rfl,fun _ => rfl,fun _ => rfl⟩,?_⟩
    refine wrap [.call .DecimalDigit []] (.head _) (by decide) ?_
    rw [off]
    exact one_digit ok
  | @more ds p _ ok ih =>
    have passOff : bindArgs k.cfg baseEnv [.pass .Sep] = baseEnv := by
      funext p; cases p <;> rfl
    obtain ⟨ns,good,read⟩ := ih _ passOff
    let left := basic .DecimalDigits ds ns
    refine ⟨[left,basic .DecimalDigit [p] [.terminal (input [p])]],⟨?_,?_,?_⟩,?_⟩
    · change 0 + [countLeftCapturingParensWithin left,0].sum = 0
      rw [show countLeftCapturingParensWithin left = 0 from good.counted];rfl
    · intro path
      change locations left (path ++ [0]) ++ [] = []
      rw [show locations left _ = [] from good.free _];rfl
    · intro root
      change (true && [early k root left,true].all id) = true
      rw [show early k root left = true from good.valid _];rfl
    · refine wrap [.call .DecimalDigits [.pass .Sep],.call .DecimalDigit []]
        (.tail _ (.head _)) (by decide) ?_
      rw [off]
      unfold Single prod at read
      rw [passOff] at read
      exact Builds.plus read (one_digit ok)

/-- DecimalDigits in an exact quantifier is independent of the pattern
flags. The generated grammar turns separator syntax off in this position. -/
theorem quantify (k : Context) (n : Nat) :
    ∃ q, Builds k k.env [.call .Quantifier []] (braces (numeral n)) [q] ∧
      Clean k q ∧ compileQuantifier q = some ⟨n,some n,true⟩ := by
  have off : bindArgs k.cfg baseEnv [.off .Sep] = baseEnv := by funext p;cases p <;> rfl
  obtain ⟨ns,clean,read⟩ := decimal_digits (k := k) (numeral_ok n).1 _ off
  let ds := numeral n
  let digits := basic .DecimalDigits ds ns
  let children := [Node.terminal (input [123]),digits,.terminal (input [125])]
  have prefixRead : Single k baseEnv .QuantifierPrefix [] (braces ds) children := by
    refine wrap [.chars [123],.call .DecimalDigits [.off .Sep],.chars [125]]
      (.tail _ (.tail _ (.tail _ (.head _)))) (by decide) ?_
    unfold Single prod at read
    rw [off] at read
    exact Builds.plus (termChars [123]) (Builds.plus read (termChars [125]))
  have built : Single k k.env .Quantifier [] (braces ds)
      [basic .QuantifierPrefix (braces ds) children] :=
    wrap [.call .QuantifierPrefix []] (.head _) (by decide) prefixRead
  refine ⟨_,built,⟨?_,?_,?_⟩,?_⟩
  · change 0 + [0 + [0,countLeftCapturingParensWithin digits,0].sum].sum = 0
    rw [show countLeftCapturingParensWithin digits = 0 from clean.counted];rfl
  · intro path
    change (locations digits (path ++ [0] ++ [1]) ++ []) ++ [] = []
    rw [show locations digits _ = [] from clean.free _];rfl
  · intro root
    change (true && [true && [true,early k root digits,true].all id].all id) = true
    rw [show early k root digits = true from clean.valid root];rfl
  · let count := numeralValue 10 (spelling (input (numeral n)))
    change some (Quantifier.mk count (some count) true) = _
    unfold count
    rw [Notation.spelling_input,(numeral_ok n).2]

end Ecma262.RegExp.Reader.Respell.Periodic.Grouped
