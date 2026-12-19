module

public import Ecma262.NumberRendering.Numeral

@[expose] public section

namespace Ecma262.Number
open Rounding Rendering

/-- The minimization is over significand lengths, irrespective of the
exponent and of the final number of characters used by the formatter. -/
def Numeral.Shortest (w : Numeral) (b : Radix) (m : Magnitude) : Prop :=
  w.represents b m ∧ ∀ u : Numeral, u.represents b m → w.k ≤ u.k

theorem Numeral.shortest_exists (b : Radix) (m : Magnitude) (nz : m ≠ 0) :
    ∃ w : Numeral, w.Shortest b m := by
  have precision : 2^53 < b.val^54 :=
    Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_left b.property.1 54)
  obtain ⟨w,rep,_⟩ := witness b m nz 54 precision
  obtain ⟨k,⟨u,rfl,ok⟩,small⟩ := least (fun k => ∃ v : Numeral, v.k = k ∧ v.represents b m)
    w.k ⟨w,rfl,rep⟩
  exact ⟨u,ok,fun v h => small v.k ⟨v,rfl,h⟩⟩

theorem Numeral.Shortest.precision {w : Numeral} (h : w.Shortest b m) (nz : m ≠ 0)
    (p : Nat) (fine : 2^53 < b.val^p) : w.k ≤ p+1 := by
  obtain ⟨candidate,rep,small⟩ := witness b m nz p fine
  exact Nat.le_trans (h.2 candidate rep) small

theorem Numeral.Shortest.digits_bound {w : Numeral} (h : w.Shortest b m) (nz : m ≠ 0) :
    w.k ≤ 55 :=
  h.precision nz 54 (Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_left b.property.1 54))

theorem Numeral.Shortest.decimal_bound {w : Numeral} (h : w.Shortest decimal m) (nz : m ≠ 0) :
    w.k ≤ 17 := h.precision nz 16 (by decide)

/-- Removing a trailing radix zero would preserve the real value and
produce a shorter witness, contradicting step 5. -/
theorem Numeral.Shortest.not_divisible {w : Numeral} (h : w.Shortest b m) : ¬ b.val ∣ w.s := by
  intro multiple
  obtain ⟨pos,lo,hi,value⟩ := h.1
  have spos := Nat.lt_of_lt_of_le (power_positive b _) lo
  have bp : 0 < b.val := by have := b.property; omega
  have two : 2 ≤ w.k := by
    have large := Nat.le_of_dvd spos multiple
    by_cases one : w.k = 1
    · rw [one,Nat.pow_one] at hi
      omega
    · omega
  let e := w.n - w.k
  have lower : b.val^(w.k-1-1) ≤ w.s / b.val := by
    rw [Nat.le_div_iff_mul_le bp,Nat.pow_pred_mul (by omega)]
    exact lo
  have upper : w.s / b.val < b.val^(w.k-1) := by
    rw [Nat.div_lt_iff_lt_mul bp,Nat.pow_pred_mul pos]
    exact hi
  have shorter := scaled_representation b m (w.s / b.val) (w.k-1) (e.toNat+1) (-e).toNat
    (by omega) lower upper (by
      rw [Nat.pow_succ,Nat.mul_comm _ b.val,← Nat.mul_assoc,Nat.div_mul_cancel multiple]
      exact value)
  have bad : w.k ≤ w.k-1 := h.2 _ shorter
  omega

namespace Rendering

theorem digits_length_le (b : Radix) (s k : Nat) (pos : 1 ≤ k) (hi : s < b.val^k) :
    (digits b s).length ≤ k := by
  have bp : 0 < b.val := by have := b.property; omega
  rw [digits]
  dsimp only
  split
  · exact pos
  next large =>
    have two : 2 ≤ k := by
      by_cases one : k = 1
      · rw [one,Nat.pow_one] at hi
        omega
      · omega
    have upper : s / b.val < b.val^(k-1) := by
      rwa [Nat.div_lt_iff_lt_mul bp,Nat.pow_pred_mul pos]
    have bound := digits_length_le b _ _ (by omega) upper
    simp
    omega
termination_by k

theorem digits_length_eq (b : Radix) (s k : Nat) (pos : 1 ≤ k)
    (lo : b.val^(k-1) ≤ s) (hi : s < b.val^k) : (digits b s).length = k := by
  have bp : 0 < b.val := by have := b.property; omega
  rw [digits]
  dsimp only
  split
  next small =>
    have one : k = 1 := by
      have h := Nat.lt_of_le_of_lt lo small
      have h : b.val^(k-1) < b.val^1 := by rwa [Nat.pow_one]
      have := (Nat.pow_lt_pow_iff_right b.property.1).mp h
      omega
    exact one.symm
  next large =>
    have two : 2 ≤ k := by
      by_cases one : k = 1
      · rw [one,Nat.pow_one] at hi
        omega
      · omega
    have lower : b.val^(k-1-1) ≤ s / b.val := by
      rwa [Nat.le_div_iff_mul_le bp,Nat.pow_pred_mul (by omega)]
    have upper : s / b.val < b.val^(k-1) := by
      rwa [Nat.div_lt_iff_lt_mul bp,Nat.pow_pred_mul pos]
    have bound := digits_length_eq b _ _ (by omega) lower upper
    simp [bound]
    omega
termination_by k

end Rendering

theorem Numeral.represents.length {w : Numeral} (h : w.represents b m) :
    (digits b w.s).length = w.k := by
  obtain ⟨pos,lo,hi,_⟩ := h
  exact digits_length_eq b _ _ pos lo hi

end Ecma262.Number
