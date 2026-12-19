module

public import Ecma262.Runtime.RegExpEscapeAudit.Hex

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpEscapeAudit
open RegExp.Escape

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

private theorem first_digit {n : Nat} (small : n < 16) :
    digits base16 n = [hex n] := by
  rw [digits]
  simp only [base16,small,↓reduceDIte]
  rfl

private theorem next_digit {n : Nat} (large : 16 ≤ n) :
    digits base16 n = digits base16 (n/16) ++ [hex n] := by
  rw [digits]
  simp only [base16,Nat.not_lt.mpr large,↓reduceDIte]
  rfl

private theorem digits16 (u : Unit16) :
    ∃ text : JSString, text.val = digits base16 u.val ∧
      StringAudit.padded text 4 (lit "0") .start =
        [hex (u.val / 4096),hex (u.val / 256),hex (u.val / 16),hex u.val] := by
  let n := u.val
  have bounded : n < 65536 := u.isLt
  change ∃ text : JSString, text.val = digits base16 n ∧ _
  by_cases one : n < 16
  · rw [first_digit one]
    refine ⟨⟨[hex n],show 1 < 2^53 by decide⟩,rfl,?_⟩
    rw [show u.val / 4096 = 0 by unfold n at one; omega,
      show u.val / 256 = 0 by unfold n at one; omega,show u.val / 16 = 0 by unfold n at one; omega]
    simp [StringAudit.padded,show (lit "0").val = [48] from rfl,StringFn.filler,n,show hex 0 = 48 from rfl]
  rw [next_digit (Nat.le_of_not_gt one)]
  by_cases two : n < 256
  · rw [first_digit (by omega)]
    refine ⟨⟨[hex (n/16),hex n],show 2 < 2^53 by decide⟩,rfl,?_⟩
    rw [show u.val / 4096 = 0 by unfold n at two; omega,
      show u.val / 256 = 0 by unfold n at two; omega]
    simp [StringAudit.padded,show (lit "0").val = [48] from rfl,StringFn.filler,n,show hex 0 = 48 from rfl]
  rw [next_digit (by omega),Nat.div_div_eq_div_mul,show 16*16 = 256 by decide]
  by_cases three : n < 4096
  · rw [first_digit (by omega)]
    refine ⟨⟨[hex (n/256),hex (n/16),hex n],show 3 < 2^53 by decide⟩,rfl,?_⟩
    rw [show u.val / 4096 = 0 by unfold n at three; omega]
    simp [StringAudit.padded,show (lit "0").val = [48] from rfl,StringFn.filler,n,show hex 0 = 48 from rfl]
  rw [next_digit (by omega),Nat.div_div_eq_div_mul,show 256*16 = 4096 by decide,first_digit (by omega)]
  exact ⟨⟨[hex (n/4096),hex (n/256),hex (n/16),hex n],show 4 < 2^53 by decide⟩,rfl,rfl⟩

/-- UnicodeEscape for any code unit is a lowercase positional numeral
padded on the left with zeroes, including a surrogate code unit. -/
theorem unicode_pad (u : Unit16) :
    ∃ text : JSString, text.val = digits base16 u.val ∧
      JSON.unicodeEscape u = [92,117] ++ StringAudit.padded text 4 (lit "0") .start := by
  obtain ⟨text,fmt,eq⟩ := digits16 u
  refine ⟨text,fmt,?_⟩
  rw [eq,←unicode]
  rfl

end Ecma262.Runtime.RegExpEscapeAudit
