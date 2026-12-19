module

public import Ecma262.Runtime.Uint8Audit.Codec

@[expose] public section

namespace Ecma262.Runtime.Uint8Audit.Hex
open Number Number.Rounding Number.Rendering Uint8
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option exponentiation.threshold 2200

def radix : Radix := ⟨16,by decide⟩

/-- The shortest-significand freedom of Number::toString has no effect
on a byte. The exponent cannot force a point inside its significand. -/
theorem integral {m : Magnitude} {w : Numeral} {x : Octet}
    (eq : ticks m = x.val * scale) (pos : 0 < x.val) (h : w.Shortest radix m) :
    (w.k : Int) ≤ w.n := by
  have small (lt : x.val < 16) : w.k ≤ 1 := by
    apply h.2 (Numeral.mk 1 1 x.val)
    refine ⟨show 1 ≤ 1 from .refl,pos,lt,?_⟩
    change roundTicks false (x.val * 1 * scale) 1 _ = _
    rw [Nat.mul_one,← eq,round_ticks_identity]
  have bound : w.k ≤ 2 ∧ (w.k = 2 → 16 < x.val) := by
    by_cases lt : x.val < 16
    · have := small lt; omega
    have two : w.k ≤ 2 := by
      apply h.2 (Numeral.mk 2 2 x.val)
      refine ⟨show 1 ≤ 2 by decide,show 16 ≤ x.val by omega,x.isLt,?_⟩
      change roundTicks false (x.val*1*scale) 1 _ = _
      rw [Nat.mul_one,← eq,round_ticks_identity]
    refine ⟨two,?_⟩
    intro k
    apply Classical.byContradiction
    intro bad
    have exact16 : x.val = 16 := by omega
    have one : w.k ≤ 1 := by
      apply h.2 (Numeral.mk 2 1 1)
      refine ⟨by decide,by decide,by decide,?_⟩
      change roundTicks false (16*scale) 1 _ = _
      rw [← exact16,← eq,round_ticks_identity]
    omega
  apply Int.le_of_not_gt
  intro short
  let d := 16^(-(w.n-w.k)).toNat
  have large : 16 ≤ d := Nat.pow_le_pow_right (by decide : 0 < 16)
    (show 1 ≤ (-(w.n-w.k)).toNat by omega)
  have best : Best (w.s*scale) d m.val := by
    have value := h.1.2.2.2
    rw [show (w.n-w.k).toNat = 0 by omega,Nat.pow_zero,Nat.mul_one] at value
    exact Index.rounded_best _ _ value
  have hi : w.s < 16^w.k := h.1.2.2.1
  have k := h.1.1
  have positive : 0 < scale := by decide
  by_cases one : w.k = 1
  · rw [one] at hi
    have lower : 15*scale ≤ ticks 0x3fee000000000000 * 16 := by decide
    have less : ticks 0x3fee000000000000 < 1*scale := by decide
    apply Index.no_between best 0x3fee000000000000
    exact .inl ⟨Nat.le_trans (Nat.mul_le_mul_right _ (show w.s ≤ 15 by omega))
      (Nat.le_trans lower (Nat.mul_le_mul_left _ large)),
      Nat.mul_lt_mul_of_pos_right (by rw [eq];exact Nat.lt_of_lt_of_le less (Nat.mul_le_mul_right _ pos))
        (by omega)⟩
  · have two : w.k = 2 := by omega
    rw [two] at hi
    obtain ⟨other,grid⟩ := Index.representable 16 (by decide)
    apply Index.no_between best other
    rw [grid,eq,Nat.mul_right_comm 16 scale d]
    left
    constructor
    · exact Nat.mul_le_mul_right _ (by omega)
    · rw [Nat.mul_right_comm x.val scale d]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (bound.2 two) (by omega)) positive

theorem append (s : Nat) (pos : 0 < s) (d : Nat) :
    digits radix (s*16^d) = digits radix s ++ List.replicate d 48 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have nz := Nat.mul_pos pos (Nat.pow_pos (n := d) (by decide : 0 < 16))
    rw [Nat.pow_succ,← Nat.mul_assoc,digits,
      dite_eq_right (show ¬s*16^d*16 < radix.val by change ¬_ < 16;omega)]
    simp [show radix.val = 16 by rfl,ih,List.replicate_succ']
    rfl

theorem numeral (x : Octet) {out : JSString}
    (render : Number.ToString (Number.ofInt x.val) radix out) :
    out.val = digits radix x.val := by
  obtain ⟨m,eq⟩ := Index.representable x.val (by omega)
  rw [Index.exact_integer eq] at render
  simp only [Number.ToString] at render
  split at render
  next z =>
    subst m
    have zero : ticks 0 = 0 := rfl
    have pos : 0 < scale := by decide
    rw [zero] at eq
    have empty : x.val = 0 := (Nat.mul_eq_zero.mp eq.symm).resolve_right (by omega)
    rw [empty,render,digits]
    rfl
  next nz =>
    have pos : 0 < x.val := by
      have h := ticks_positive m nz
      rw [eq] at h
      exact Nat.pos_of_mul_pos_right h
    obtain ⟨w,rep,minimal,text⟩ := render
    have layout := integral eq pos (w := w) ⟨rep,minimal⟩
    have value := rep.2.2.2
    simp only [show (-(w.n-w.k)).toNat = 0 by omega,Nat.pow_zero] at value
    have exactValue : w.s*16^(w.n-w.k).toNat = x.val := Index.integer_unique eq (by omega) value
    have lead : 0 < w.s := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 16)) rep.2.1
    rw [text]
    simp only [Numeral.format,ite_eq_left (Or.inl (by decide : radix.val ≠ 10)),
      ite_eq_left layout,Bool.false_eq_true,↓reduceIte,List.nil_append]
    rw [← exactValue,append _ lead,show w.n.toNat-w.k = (w.n-w.k).toNat by omega]

def padded (x : Octet) : JSString := ⟨hexDigits x,by simp [hexDigits]⟩

theorem shortened (x : Octet) :
    digits radix x.val =
      if x.val < 16 then [digit ⟨x.val % 16,by omega⟩] else hexDigits x := by
  rw [digits]
  by_cases small : x.val < 16
  · rw [dite_eq_left (show x.val < radix.val from small),ite_eq_left small]
    rfl
  · rw [dite_eq_right (show ¬x.val < radix.val from small),ite_eq_right small,digits,
      dite_eq_left (show x.val / radix.val < radix.val by change x.val / 16 < 16;omega)]
    simp [radix,hexDigits,Nat.mod_eq_of_lt (show x.val/16 < 16 by omega)]

/-- Real Number::toString followed by StringPad at width 2. Every permitted
numeral yields the exact same pair of lowercase hexadecimal digits. -/
theorem padded_pair (δ : Dispatch) (h : Heap) (x : Octet) {out : JSString}
    (render : Number.ToString (Number.ofInt x.val) radix out) :
    Runs δ h (StringFn.stringPad out 2 (lit "0") .start) h (.ok (padded x)) := by
  have val := (numeral x render).trans (shortened x)
  unfold StringFn.stringPad
  split at val
  · rename_i small
    rw [val,ite_eq_right (by simp only [List.length_cons,List.length_nil];decide)]
    dsimp only
    have head : digit ⟨x.val / 16,by omega⟩ = 48 := by
      simp only [digit,Fin.ext_iff,ite_eq_left (show x.val / 16 < 10 by omega)]
      omega
    have text : StringFn.filler (lit "0").val (2 - [digit ⟨x.val % 16,by omega⟩].length) ++
        [digit ⟨x.val % 16,by omega⟩] = (padded x).val := by
      simp only [padded,hexDigits,head]
      change StringFn.filler (lit "0").val 1 ++ _ = _
      rw [show StringFn.filler (lit "0").val 1 = [48] by decide]
      rfl
    rw [text]
    exact .step (.string (padded x).property) .done
  · have same : out = padded x := Subtype.ext val
    subst out
    rw [ite_eq_left (.inl (show 2 ≤ 2 by decide))]
    exact .done

theorem render (δ : Dispatch) (h : Heap) (xs : Memory.Bytes) :
    toHex xs = (xs.map (fun x => (padded x).val)).flatten ∧
    ∀ x ∈ xs, ∃ raw, Number.ToString (Number.ofInt x.val) radix raw ∧
      Runs δ h (StringFn.stringPad raw 2 (lit "0") .start) h (.ok (padded x)) := by
  refine ⟨by simp [toHex,padded,List.flatMap_def],?_⟩
  intro x _
  obtain ⟨raw,num⟩ := Number.ToString.total (Number.ofInt x.val) radix
  exact ⟨raw,num,padded_pair δ h x num⟩

end Ecma262.Runtime.Uint8Audit.Hex
