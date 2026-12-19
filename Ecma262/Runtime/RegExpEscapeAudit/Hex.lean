module

public import Ecma262.IndexProof.Numeral
public import Ecma262.Runtime.StringAudit.Size
public import Ecma262.Runtime.JSONStringProof.Quote

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpEscapeAudit
open RegExp RegExp.Escape Number Number.Rounding Number.Rendering

set_option maxRecDepth 8192
set_option exponentiation.threshold 2200
set_option maxHeartbeats 1700000

def base16 : Radix := ⟨16,by decide⟩

theorem hex_unit (n : Nat) : hex n = JSON.hexUnit n := by
  unfold hex digit JSON.hexUnit
  split <;> rfl

theorem unicode (u : Unit16) : unicodeEscape u = JSON.unicodeEscape u := by
  simp only [unicodeEscape,JSON.unicodeEscape,hex_unit]

theorem value (n : Nat) : NumericText.digitValue (hex n).val = n % 16 := by
  rw [hex_unit,JSON.Quote.hex_value]

theorem byte_value {n : Nat} (hi : n ≤ 255) :
    NumericText.digitValue (hex (n/16)).val * 16 + NumericText.digitValue (hex n).val = n := by
  rw [value,value]; omega

private theorem two_digits {n : Nat} (lo : 16 ≤ n) (hi : n ≤ 255) :
    digits base16 n = [hex (n/16),hex n] := by
  rw [digits]
  simp only [base16,show ¬ n < 16 from Nat.not_lt.mpr lo,↓reduceDIte]
  rw [digits]
  simp only [show n / 16 < 16 by omega,↓reduceDIte]
  rfl

private theorem zeros {n : Nat} (pos : 0 < n) (k : Nat) :
    digits base16 (n*16^k) = digits base16 n ++ List.replicate k 48 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc,digits]
    have ge : 16 ≤ n * 16^k * 16 := Nat.le_mul_of_pos_left _
      (Nat.mul_pos pos (Nat.pow_pos (by decide)))
    simp only [base16,show ¬ n * 16^k * 16 < 16 from Nat.not_lt.mpr ge,↓reduceDIte,
      Nat.mul_div_cancel _ (by decide : 0 < 16),Nat.mul_mod_left]
    rw [List.replicate_succ',←List.append_assoc]
    exact congrArg (· ++ [48]) ih

/-- For the branch which emits a byte escape, a fractional significand
with at most two digits represents at most 255/16. That value is itself
on the binary64 grid and cannot round up to any of the relevant bytes. -/
private theorem layout {m : Magnitude} {w : Numeral} {n : Nat}
    (eq : ticks m = n*scale) (lo : 16 ≤ n) (hi : n ≤ 255)
    (ok : w.Shortest base16 m) : (w.k : Int) ≤ w.n := by
  have admissible : (Numeral.mk 2 2 n).represents base16 m := by
    refine ⟨show 1 ≤ 2 by decide,lo,show n < 16^2 by omega,?_⟩
    change roundTicks false (n*1*scale) 1 _ = _
    rw [Nat.mul_one,←eq,round_ticks_identity]
  have short : w.k ≤ 2 := ok.2 _ admissible
  apply Int.le_of_not_gt
  intro bad
  let d := 16^(-(w.n-w.k)).toNat
  have large : 16 ≤ d := Nat.pow_le_pow_right (by decide : 0 < 16)
    (show 1 ≤ (-(w.n-w.k)).toNat by omega)
  have best : Best (w.s*scale) d m.val := by
    have repr := ok.1.2.2.2
    rw [show (w.n-w.k).toNat = 0 by omega,Nat.pow_zero,Nat.mul_one] at repr
    exact Index.rounded_best _ _ repr
  have small : w.s ≤ 255 := Nat.le_of_lt_succ
    (Nat.lt_of_lt_of_le ok.1.2.2.1 (Nat.pow_le_pow_right (by decide : 0 < 16) short))
  have a : 255 * scale ≤ ticks 0x402fe00000000000 * 16 := by decide
  have b : ticks 0x402fe00000000000 < 16 * scale := by decide
  apply Index.no_between best 0x402fe00000000000
  left
  rw [eq]
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ small) (Nat.le_trans a (Nat.mul_le_mul_left _ large)),
    Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le b (Nat.mul_le_mul_right _ lo)) (by omega)⟩

/-- All permitted shortest Number::toString choices yield the same
two lowercase digits for every code point taking either byte branch. -/
theorem rendering {n : Nat} (lo : 16 ≤ n) (hi : n ≤ 255) {s : JSString}
    (ok : Number.ToString (Number.ofInt n) base16 s) :
    s.val = [hex (n/16),hex n] := by
  obtain ⟨m,eq⟩ := Index.representable n (by omega)
  have nz : m ≠ 0 := by
    intro zero
    rw [zero,show ticks 0 = 0 from rfl] at eq
    exact (Nat.ne_of_gt (Nat.mul_pos (by omega : 0 < n) (by decide : 0 < scale))) eq.symm
  rw [Index.exact_integer eq] at ok
  simp only [Number.ToString,nz,Bool.false_eq_true,ite_false,List.nil_append] at ok
  obtain ⟨w,rep,minimal,text⟩ := ok
  have order := layout eq lo hi (w := w) ⟨rep,minimal⟩
  have exact := rep.2.2.2
  simp only [show (-(w.n-w.k)).toNat = 0 by omega,Nat.pow_zero] at exact
  have same : w.s*16^(w.n-w.k).toNat = n := Index.integer_unique eq (by omega) exact
  have nonzero : 0 < w.s := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 16)) rep.2.1
  rw [text,Numeral.format]
  dsimp only
  rw [ite_eq_left (Or.inl (by decide : base16.val ≠ 10)),ite_eq_left order,
    show w.n.toNat-w.k = (w.n-w.k).toNat by omega,←zeros nonzero,same,two_digits lo hi]

theorem pad {n : Nat} (lo : 16 ≤ n) (hi : n ≤ 255) {s : JSString}
    (ok : Number.ToString (Number.ofInt n) base16 s) :
    s.val.length = 2 ∧ byteEscape n = [92,120] ++ s.val ∧
    byteEscape n = [92,120] ++ StringAudit.padded s 2 (lit "0") .start := by
  simp [byteEscape,StringAudit.padded,rendering lo hi ok]

end Ecma262.Runtime.RegExpEscapeAudit
