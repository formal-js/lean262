module

public import Ecma262.Date
public import Ecma262.IndexProof.Numeral

@[expose] public section

namespace Ecma262.Date
open Number

set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Exact

/-- Includes both endpoints of the consecutive binary64 integer grid. -/
theorem integer (z : Int) (bound : z.natAbs ≤ 2^53) :
    ∃ m, ofInt z = finite (decide (z < 0)) m ∧ ticks m = z.natAbs * scale := by
  obtain ⟨m,eq⟩ := Index.representable _ bound
  exact ⟨m,by unfold ofInt; rw [← eq,round_ticks_identity],eq⟩

theorem finite_int (z : Int) (bound : z.natAbs ≤ 2^53) :
    (ofInt z).isFinite = true ∧ (ofInt z).isIntegral = true ∧ (ofInt z).intForBits = z := by
  obtain ⟨m,eq,grid⟩ := integer z bound
  rw [eq,isIntegral,intForBits,grid,Nat.mul_div_cancel _ (by decide)]
  refine ⟨rfl,by simp,?_⟩
  simp only [signed,decide_eq_true_eq]
  split <;> omega

theorem coordinate (z : Int) :
    signed (decide (z < 0)) (z.natAbs * scale) = z * (scale : Int) := by
  simp only [signed,decide_eq_true_eq,Int.natCast_mul]
  split
  · rw [← Int.neg_mul,show -(z.natAbs : Int) = z by omega]
  · rw [Int.natAbs_of_nonneg (by omega)]

theorem add (x y : Int) (hx : x.natAbs ≤ 2^53) (hy : y.natAbs ≤ 2^53) :
    (ofInt x).add (ofInt y) = ofInt (x+y) := by
  obtain ⟨m,eq,grid⟩ := integer x hx
  obtain ⟨n,eq',grid'⟩ := integer y hy
  rw [eq,eq',Number.add,grid,grid',coordinate,coordinate,← Int.add_mul]
  have pos : 0 < (scale : Int) := by decide
  have sign : (decide ((x+y) * (scale : Int) < 0) || (decide (x<0) && decide (y<0))) =
      decide (x+y < 0) := by
    simp only [show ((x+y) * (scale : Int) < 0) = (x+y < 0) from
      propext (by simpa using (Int.mul_lt_mul_right (b := x+y) (c := 0) pos))]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    omega
  simp only [sign,Int.natAbs_mul,Int.natAbs_natCast,ofInt]

/-- Multiplication by a strictly positive integral time constant
preserves the positive sign of zero. -/
theorem multiply (x y : Int) (hx : x.natAbs ≤ 2^53) (hy : y.natAbs ≤ 2^53) (pos : 0 < y) :
    (ofInt x).multiply (ofInt y) = ofInt (x*y) := by
  obtain ⟨m,eq,grid⟩ := integer x hx
  obtain ⟨n,eq',grid'⟩ := integer y hy
  have sign : (decide (x < 0) ^^ decide (y < 0)) = decide (x*y < 0) := by
    simp [show ¬ y < 0 by omega,show (x*y < 0) = (x < 0) from
      propext (by simpa using (Int.mul_lt_mul_right (b := x) (c := 0) pos))]
  have round := roundTicks_scaled (decide (x*y < 0)) ((x*y).natAbs * scale) 1 scale
    (by decide) (by decide)
  simp only [Nat.one_mul] at round
  rw [eq,eq',Number.multiply,grid,grid',sign,show x.natAbs * scale * (y.natAbs * scale) =
    (x*y).natAbs * scale * scale by rw [Int.natAbs_mul]; ac_rfl,round]
  rfl

theorem minus_one (x : Int) (hx : x.natAbs ≤ 2^53) :
    (ofInt x).subtract .one = ofInt (x-1) := by
  rw [subtract,show unaryMinus one = ofInt (-1) by decide,Int.sub_eq_add_neg]
  exact add x (-1) hx (by decide)

end Exact

/-- NaN denotes no instant. A finite value is a signed integer count
of milliseconds, with only +0 denoting the instant of the epoch. -/
def isTimeValue (n : Number) : Prop :=
  n = .nan ∨ (n.isIntegral = true ∧ n ≠ .negZero ∧ n.intForBits.natAbs ≤ 8640000000000000)

def timeNumber : Option Time → Number
  | none => .nan
  | some t => .ofInt t.val

theorem time_exact (t : Time) :
    (ofInt t.val).isFinite = true ∧ (ofInt t.val).isIntegral = true ∧
    (ofInt t.val).intForBits = t.val :=
  Exact.finite_int _ (by have := t.property; omega)

theorem time_fixed (t : Time) : timeClip (ofInt t.val) = ofInt t.val := by
  have range : t.val.natAbs ≤ 8640000000000000 := by have := t.property; omega
  obtain ⟨m,eq,grid⟩ := Exact.integer t.val (by omega)
  have small : ¬ticks m > 8640000000000000 * scale := Nat.not_lt.mpr (by
    rw [grid]; exact Nat.mul_le_mul_right _ range)
  have whole := (time_exact t).2.2
  rw [eq,intForBits] at whole
  rw [eq,timeClip,ite_eq_right small,whole,eq]

theorem never_minus_zero (z : Int) : ofInt z ≠ negZero := by
  by_cases neg : z < 0
  · have large : 0 < z.natAbs * scale := Nat.mul_pos (by omega) (by decide)
    have := (roundTicks_zero_iff (decide (z < 0)) (z.natAbs * scale) 1 (by decide))
    simp [neg] at this
    unfold ofInt negZero
    simp only [neg,decide_true]
    intro zero
    have := this.mp zero
    omega
  · unfold ofInt negZero roundTicks
    simp [neg]
    split <;> simp

theorem encoded (t : Option Time) : isTimeValue (timeNumber t) := by
  cases t with
  | none => exact .inl rfl
  | some t =>
    exact .inr ⟨(time_exact t).2.1,never_minus_zero _,by
      rw [timeNumber,(time_exact t).2.2]; have := t.property; omega⟩

/-- This is the strict magnitude test in TimeClip, before truncation.
In particular both boundary milliseconds are retained. -/
def clipInstant : Number → Option Time
  | .finite s m =>
    if h : ticks m ≤ 8640000000000000 * scale then
      some ⟨signed s (ticks m / scale),by
        have le := Nat.div_le_div_right (c := scale) h
        rw [Nat.mul_div_cancel _ (by decide)] at le
        generalize ticks m / scale = i at *
        unfold signed
        split <;> omega⟩
    else none
  | _ => none

theorem clip_eq (n : Number) : timeClip n = timeNumber (clipInstant n) := by
  cases n with
  | nan | inf => rfl
  | finite s m =>
    by_cases le : ticks m ≤ 8640000000000000 * scale
    · simp [clipInstant,timeClip,timeNumber,le,Nat.not_lt.mpr le]
    · simp [clipInstant,timeClip,timeNumber,le,Nat.lt_of_not_le le]

theorem timeClip_valid (n : Number) : isTimeValue (timeClip n) := by
  rw [clip_eq]
  exact encoded _

theorem clip_nan_iff (n : Number) :
    timeClip n = .nan ↔ n.isFinite = false ∨
      ∃ s m, n = .finite s m ∧ ticks m > 8640000000000000 * scale := by
  cases n with
  | nan | inf => simp [timeClip,isFinite]
  | finite s m =>
    rw [timeClip]
    split
    · rename_i large
      exact iff_of_true rfl (.inr ⟨s,m,rfl,large⟩)
    · rename_i le
      have h : (signed s (ticks m / scale)).natAbs ≤ 2^53 := by
        have := Nat.div_le_div_right (c := scale) (Nat.le_of_not_lt le)
        rw [Nat.mul_div_cancel _ (by decide)] at this
        generalize ticks m / scale = i at *
        unfold signed
        split <;> omega
      obtain ⟨_,eq,_⟩ := Exact.integer _ h
      rw [eq]
      constructor
      · intro bad; contradiction
      · rintro (bad|⟨a,b,eq,big⟩)
        · contradiction
        · cases eq; exact False.elim (le big)

/-- Converting an integral Number back to a mathematical integer loses
only the sign of zero. -/
theorem integral_roundtrip {n : Number} (whole : n.isIntegral = true) (notMinus : n ≠ negZero) :
    ofInt n.intForBits = n := by
  cases n with
  | nan | inf => contradiction
  | finite s m =>
    have divisible : ticks m % scale = 0 := by simpa [isIntegral] using whole
    have undo : ticks m / scale * scale = ticks m :=
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero divisible)
    have sign : decide (signed s (ticks m / scale) < 0) = s := by
      cases s with
      | false => generalize ticks m / scale = i; simp [signed]
      | true =>
        have nz : m ≠ 0 := by intro z; subst m; exact notMinus rfl
        have pos := ticks_positive m nz
        have nonzero : ticks m / scale ≠ 0 := by
          intro h
          rw [h,Nat.zero_mul] at undo
          omega
        generalize ticks m / scale = i at *
        simp [signed]; omega
    have abs : (signed s (ticks m / scale)).natAbs = ticks m / scale := by
      generalize ticks m / scale = i
      cases s <;> simp [signed]
    rw [intForBits,ofInt,sign,abs,undo,round_ticks_identity]

theorem timeValue_iff (n : Number) :
    isTimeValue n ↔ ∃ t : Option Time, timeNumber t = n := by
  constructor
  · rintro (rfl|⟨whole,nz,le⟩)
    · exact ⟨none,rfl⟩
    · exact ⟨some ⟨n.intForBits,by omega⟩,integral_roundtrip whole nz⟩
  · rintro ⟨t,rfl⟩
    exact encoded t

theorem timeNumber_injective {a b : Option Time} (eq : timeNumber a = timeNumber b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some t =>
      have := (time_exact t).1
      rw [← show .nan = ofInt t.val from eq] at this
      contradiction
  | some t =>
    cases b with
    | none =>
      have := (time_exact t).1
      rw [show ofInt t.val = .nan from eq] at this
      contradiction
    | some u =>
      have same := congrArg intForBits eq
      rw [timeNumber,timeNumber,(time_exact t).2.2,(time_exact u).2.2] at same
      exact congrArg some (Subtype.ext same)

theorem timeClip_fixed_iff (n : Number) : timeClip n = n ↔ isTimeValue n := by
  constructor
  · intro eq
    exact eq ▸ timeClip_valid n
  · intro h
    obtain ⟨_|t,rfl⟩ := (timeValue_iff n).mp h
    · rfl
    · exact time_fixed t

theorem timeClip_idempotent (n : Number) : timeClip (timeClip n) = timeClip n :=
  (timeClip_fixed_iff _).mpr (timeClip_valid _)

/-- Integers outside the consecutive binary64 grid can round or overflow,
but they cannot round into the safe integer interval. -/
theorem Exact.less_integer (i z : Int) (bound : i.natAbs < 2^53) :
    (ofInt i).lessThan (ofInt z) = some (decide (i < z)) := by
  obtain ⟨m,value,grid⟩ := Exact.integer i (by omega)
  have pos : 0 < scale := by decide
  rw [value]
  by_cases small : z.natAbs ≤ 2^53
  · obtain ⟨n,eq,eq'⟩ := Exact.integer z small
    rw [eq,lessThan,grid,eq',Exact.coordinate,Exact.coordinate]
    simp only [Int.mul_lt_mul_right (show 0 < (scale : Int) by decide)]
  have below : ticks m < 2^53 * scale := by
    rw [grid]; exact Nat.mul_lt_mul_of_pos_right bound pos
  rw [ofInt]
  unfold roundTicks
  dsimp only
  split
  next lt =>
    let n : Magnitude := ⟨_,lt⟩
    have best : Rounding.Best (z.natAbs * scale) 1 n.val :=
      Index.rounded_best (by decide) _ (by unfold roundTicks; dsimp only; rw [dite_eq_left lt])
    have large : 2^53 * scale ≤ ticks n := by
      obtain ⟨k,atEdge⟩ := Index.representable (2^53) (Nat.le_refl _)
      apply Nat.le_of_not_lt
      intro fail
      apply Index.no_between best k
      right
      rw [Nat.mul_one,Nat.mul_one,atEdge]
      exact ⟨fail,Nat.mul_le_mul_right _ (by omega)⟩
    change lessThan (.finite _ m) (.finite _ n) = _
    rw [lessThan]
    simp only [Option.some.injEq,decide_eq_decide,signed,decide_eq_true_eq]
    split <;> split <;> omega
  · simp only [lessThan,Bool.not_eq_eq_eq_not,Option.some.injEq]
    apply Bool.eq_iff_iff.mpr
    simp
    omega

theorem time_less_integer (t : Time) (z : Int) :
    (ofInt t.val).lessThan (ofInt z) = some (decide (t.val < z)) :=
  Exact.less_integer _ _ (by have := t.property; omega)

theorem integer_time_iff (z : Int) : isTimeValue (ofInt z) ↔ z.natAbs ≤ 8640000000000000 := by
  constructor
  · intro h
    have lo := Exact.less_integer (-8640000000000001) z (by decide)
    have hi := Exact.less_integer 8640000000000000 z (by decide)
    obtain ⟨_|t,eq⟩ := (timeValue_iff _).mp h
    · rw [← eq,timeNumber] at lo
      contradiction
    · rw [← eq,timeNumber,Exact.less_integer _ _ (by decide)] at lo hi
      simp only [Option.some.injEq,decide_eq_decide] at lo hi
      have := t.property
      omega
  · exact fun small => encoded (some ⟨z,by omega⟩)

end Ecma262.Date
