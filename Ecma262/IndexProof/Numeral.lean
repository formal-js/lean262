module

public import Ecma262.NumberRendering
public import Ecma262.Runtime.FormattingProof.Spelling

@[expose] public section

namespace Ecma262.Index
open Number Number.Rounding Number.Rendering Runtime.NumberFormat
set_option exponentiation.threshold 2200

/-- Every whole value through 2^53, including the first integer outside
the safe interval, is a point on the binary64 grid. -/
theorem representable (i : Nat) (bound : i ≤ 2^53) :
    ∃ m : Magnitude, ticks m = i*scale := by
  rcases Nat.eq_or_lt_of_le bound with rfl | lt
  · exact ⟨0x4340000000000000,by decide⟩
  let a := i*scale
  let s := a.log2-52
  let q := a / 2^s
  have range := significand_range a
  have step : s ≤ 1074 := by
    by_cases z : a = 0
    · simp [s,z]
    have small : a < 2^1127 := by
      change i*scale < 2^53 * scale
      exact Nat.mul_lt_mul_of_pos_right lt (by decide)
    have := (Nat.log2_lt z).mpr small
    unfold s; omega
  have exactGrid : grid (s*2^52+q) = a := by
    rw [grid_block _ _ range.1 (Nat.le_of_lt range.2)]
    exact Nat.div_mul_cancel (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 step) i)
  have low : s*2^52+q < limit := by
    apply Nat.lt_of_not_le
    intro h
    have large := grid_mono h
    rw [grid_limit,exactGrid] at large
    have := Nat.le_of_mul_le_mul_right large (show 0 < scale by decide)
    omega
  exact ⟨⟨_,low⟩,exactGrid⟩

theorem exact_integer {m : Magnitude} (eq : ticks m = i*scale) :
    ofInt i = finite false m := by
  change roundTicks (decide ((i:Int) < 0)) (i*scale) 1 _ = _
  rw [← eq,show decide ((i:Int) < 0) = false by simp,round_ticks_identity]

theorem rounded_best {n d : Nat} (hd : 0 < d) (m : Magnitude)
    (h : roundTicks false n d hd = .finite false m) :
    Best n d m.val := by
  have best := rank_best n d hd
  unfold roundTicks at h
  dsimp only at h
  split at h
  next lt =>
    have eq : rank n d = m.val := congrArg Fin.val (Number.finite.inj h).2
    change rank n d < limit at lt
    rwa [Nat.min_eq_left (Nat.le_of_lt lt),eq] at best
  · contradiction

/-- A distinct representable magnitude between the input and the proposed
answer would have strictly smaller absolute rounding error. -/
theorem no_between {n d : Nat} {m : Magnitude} (h : Best n d m.val) (other : Magnitude)
    (between : n ≤ ticks other*d ∧ ticks other*d < ticks m*d ∨
        ticks m*d < ticks other*d ∧ ticks other*d ≤ n) : False := by
  have ne : other.val ≠ m.val := by
    intro eq
    rw [Fin.ext eq] at between
    omega
  have better := h.2 other.val (Nat.le_of_lt other.isLt) ne
  unfold Rounding.preferred Rounding.distance at better
  rw [grid_finite,grid_finite] at better
  omega

theorem integer_unique {m : Magnitude} (eq : ticks m = i*scale) (bound : i < 2^53)
    (value : roundTicks false (t*scale) 1 (by decide) = .finite false m) : t = i := by
  have h := rounded_best _ _ value
  have pos : 0 < scale := by decide
  rcases Nat.lt_trichotomy t i with lt | same | gt
  · obtain ⟨other,smaller⟩ := representable t (by omega)
    apply False.elim (no_between h other _)
    left
    rw [eq,smaller,Nat.mul_one,Nat.mul_one]
    exact ⟨Nat.le_refl _,Nat.mul_lt_mul_of_pos_right lt pos⟩
  · exact same
  · obtain ⟨other,larger⟩ := representable (i+1) bound
    apply False.elim (no_between h other _)
    right
    rw [eq,larger,Nat.mul_one,Nat.mul_one]
    exact ⟨Nat.mul_lt_mul_of_pos_right (by omega) pos,Nat.mul_le_mul_right _ gt⟩

theorem whole_representation {m : Magnitude} (eq : ticks m = i*scale)
    (lower : 10^j ≤ i) (upper : i < 10^(j+1)) :
    (Numeral.mk (↑(j+1 : Nat)) (j+1) i).represents decimal m := by
  refine ⟨Nat.succ_pos _,lower,upper,?_⟩
  simp only [Int.sub_self,Int.toNat_zero,Int.neg_zero,Nat.pow_zero,Nat.mul_one]
  rw [← eq,round_ticks_identity]

theorem unit_representation {j : Nat} {m : Magnitude} (eq : ticks m = 10^j * scale) :
    (Numeral.mk ((j:Int)+1) 1 1).represents decimal m := by
  exact scaled_representation decimal m 1 1 j 0 (by decide) (by decide) (by decide) (by
    change roundTicks false (1*10^j*scale) 1 _ = _
    rw [Nat.one_mul,← eq,round_ticks_identity])

theorem size_of_shortest {m : Magnitude} {w : Numeral}
    (eq : ticks m = i*scale) (pos : 0 < i) (h : w.Shortest decimal m) :
    10^(w.k-1) ≤ i ∧ (10^(w.k-1) = i → w.k = 1) := by
  obtain ⟨j,lo,hi⟩ := power_band decimal (start := 1) (by decide) pos
  rw [Nat.one_mul] at lo hi
  have shorter : w.k ≤ j+1 := h.2 _ (whole_representation eq lo hi)
  refine ⟨Nat.le_trans (Nat.pow_le_pow_right (by decide) (show w.k-1 ≤ j by omega)) lo,?_⟩
  intro same
  have unit : w.k ≤ 1 := h.2 _ (unit_representation (j := w.k-1) (by rwa [same]))
  exact Nat.le_antisymm unit h.1.1

/-- If the decimal point were inside the shortest significand, its
value would be below 10^(k−1). Usually this power of ten is itself a
closer exact grid point. Equality forces k = 1 and i = 1, in which case
15/16 separates every possible one-digit fraction from 1. -/
theorem integral_layout {m : Magnitude} {w : Numeral}
    (eq : ticks m = i*scale) (pos : 0 < i) (bound : i < 2^53)
    (h : w.Shortest decimal m) : (w.k : Int) ≤ w.n := by
  apply Int.le_of_not_gt
  intro short
  obtain ⟨size,unit⟩ := size_of_shortest eq pos h
  let d := 10^(-(w.n-w.k)).toNat
  have large : 10 ≤ d := Nat.pow_le_pow_right (by decide : 0 < 10)
    (show 1 ≤ (-(w.n-w.k)).toNat by omega)
  have best : Best (w.s*scale) d m.val := by
    have value := h.1.2.2.2
    rw [show (w.n-w.k).toNat = 0 by omega,Nat.pow_zero,Nat.mul_one] at value
    exact rounded_best _ _ value
  have high : w.s < 10^w.k := h.1.2.2.1
  have positive : 0 < scale := by decide
  rcases Nat.eq_or_lt_of_le size with same | lt
  · have one := unit same
    rw [one] at high same
    have lower : 9*scale ≤ ticks 0x3fee000000000000 * 10 := by decide
    have less : ticks 0x3fee000000000000 < 10^(1-1)*scale := by decide
    apply no_between best 0x3fee000000000000
    exact .inl ⟨Nat.le_trans (Nat.mul_le_mul_right _ (show w.s ≤ 9 by omega))
      (Nat.le_trans lower (Nat.mul_le_mul_left _ large)),
      Nat.mul_lt_mul_of_pos_right (by rwa [eq,← same]) (by omega)⟩
  · obtain ⟨other,exactGrid⟩ := representable (10^(w.k-1)) (by omega)
    have k := h.1.1
    have upper : w.s ≤ 10^(w.k-1)*10 := by
      rw [← Nat.pow_succ,show (w.k-1).succ = w.k by omega]
      exact Nat.le_of_lt high
    apply no_between best other
    rw [exactGrid,eq,Nat.mul_right_comm (10^(w.k-1)) scale d]
    left
    constructor
    · exact Nat.mul_le_mul_right _ (Nat.le_trans upper (Nat.mul_le_mul_left _ large))
    · rw [Nat.mul_right_comm i scale d]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right lt (by omega)) positive

theorem append_zeros {s : Nat} (pos : 0 < s) (d : Nat) :
    digits decimal (s*10^d) = digits decimal s ++ List.replicate d 48 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ,Nat.mul_comm (10^d),Nat.mul_left_comm,
      show 10*(s*10^d) = 10*(s*10^d)+0 from rfl,
      digits_append (Nat.mul_pos pos (Nat.pow_pos (by decide))) (by decide : 0 < 10),
      ih,List.append_assoc,List.replicate_succ']
    rfl

theorem shortest_digits {m : Magnitude} {w : Numeral}
    (eq : ticks m = i*scale) (pos : 0 < i) (bound : i < 2^53)
    (h : w.Shortest decimal m) : w.format decimal = digits decimal i := by
  have layout := integral_layout eq pos bound h
  have value := h.1.2.2.2
  simp only [show (-(w.n-w.k)).toNat = 0 by omega,Nat.pow_zero] at value
  have exactValue : w.s*10^(w.n-w.k).toNat = i := integer_unique eq bound value
  have low : 10^(w.k-1) ≤ w.s := h.1.2.1
  have k := h.1.1
  have upper : w.n ≤ 16 := by
    apply Int.le_of_not_gt
    intro bad
    have grow := Nat.mul_le_mul_right (10^(w.n-w.k).toNat) low
    rw [exactValue,← Nat.pow_add] at grow
    have huge := Nat.pow_le_pow_right (by decide : 0 < 10)
      (show 16 ≤ w.k-1+(w.n-w.k).toNat by omega)
    omega
  have nz := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) low
  unfold Numeral.format
  dsimp only
  rw [ite_eq_left (Or.inr (by omega)),ite_eq_left layout,← exactValue,
    append_zeros nz,show w.n.toNat-w.k = (w.n-w.k).toNat by omega]

/-- Every allowed shortest decimal rendering of a nonnegative safe
integer consists of precisely its ordinary base-ten digits. -/
theorem finite_digits {m : Magnitude} {out : JSString} (eq : ticks m = i*scale)
    (bound : i < 2^53) (render : Number.ToString (.finite false m) decimal out) :
    out.val = digits decimal i := by
  simp only [Number.ToString] at render
  split at render
  next z =>
    subst m
    have : i = 0 := by
      have zero : ticks 0 = 0 := rfl
      have pos : 0 < scale := by decide
      rw [zero] at eq
      rcases Nat.mul_eq_zero.mp eq.symm with hi | hs
      · exact hi
      · omega
    rw [this,render]
    exact (digits_single (by decide : 0 < 10)).symm
  next nz =>
    have pos : 0 < i := by
      have h := ticks_positive m nz
      rw [eq] at h
      exact Nat.pos_of_mul_pos_right h
    obtain ⟨w,rep,minimal,text⟩ := render
    rw [text,shortest_digits eq pos bound ⟨rep,minimal⟩]; rfl

theorem ofInt_digits (i : Nat) (bound : i < 2^53)
    (render : Number.ToString (ofInt i) decimal out) : out.val = digits decimal i := by
  obtain ⟨m,eq⟩ := representable i (Nat.le_of_lt bound)
  rw [exact_integer eq] at render
  exact finite_digits eq bound render

end Ecma262.Index
