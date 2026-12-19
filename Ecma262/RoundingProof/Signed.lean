module

public import Ecma262.RoundingProof.Nearest

@[expose] public section

namespace Ecma262.Number
set_option exponentiation.threshold 2200
namespace Rounding

/-- The integer significand used by the Number Type clause. The extra
±2¹⁰²⁴ endpoints have significand 2⁵³ at exponent 971. -/
def significand (k : Nat) : Nat :=
  if k = limit then 2^53
  else if k / 2^52 = 0 then k
  else 2^52 + k % 2^52

theorem parity (k : Nat) : significand k % 2 = k % 2 := by
  unfold significand limit
  split
  · omega
  split <;> omega

/-- A signed rank in [-limit,limit] represents one candidate in the
draft's selection set. Integer zero contributes a single candidate.
The physical value is coordinate / scale. -/
def coordinate (k : Int) : Int := signed (decide (k < 0)) (grid k.natAbs)

theorem coordinate_finite (neg : Bool) (m : Magnitude) :
    coordinate (signed neg m.val) = signed neg (ticks m) := by
  cases neg
  · simp [coordinate,signed,grid_finite]; omega
  by_cases h : m.val = 0
  · rw [← grid_finite,h,grid_zero]
    simp [signed,coordinate,grid_zero]
  simp [coordinate,signed,grid_finite, Nat.pos_of_ne_zero h]

theorem coordinate_limit (neg : Bool) :
    coordinate (signed neg limit) = signed neg (2^1024 * scale) := by
  have pos : 0 < limit := by decide
  cases neg <;> simp [coordinate,signed,grid_limit,pos] <;> omega

/-- For a mathematical input z / (d * scale), the error numerator uses
the common positive denominator d * scale. -/
def error (z : Int) (d : Nat) (k : Int) : Nat :=
  (z - coordinate k * (d : Int)).natAbs

def BestSigned (z : Int) (d : Nat) (r : Int) : Prop :=
  r.natAbs ≤ limit ∧ ∀ k : Int, k.natAbs ≤ limit → k ≠ r →
    error z d r < error z d k ∨
      (error z d r = error z d k ∧
       significand r.natAbs % 2 = 0 ∧ significand k.natAbs % 2 = 1)

theorem BestSigned.unique {z r s : Int} {d : Nat} (hr : BestSigned z d r)
    (hs : BestSigned z d s) : r = s := by
  by_cases same : r = s
  · exact same
  have a := hr.2 s hs.1 (Ne.symm same)
  have b := hs.2 r hr.1 same
  omega

def withSign (z : Int) (r : Nat) : Int := signed (decide (z < 0)) r

theorem abs_withSign (z : Int) (r : Nat) : (withSign z r).natAbs = r := by
  simp [withSign,signed]
  split <;> simp

theorem error_same (z : Int) (d r : Nat) :
    error z d (withSign z r) = distance z.natAbs d r := by
  unfold error coordinate distance
  rw [abs_withSign]
  by_cases zero : r = 0
  · simp [zero,grid_zero,signed]
  have nz : 0 < r := by omega
  by_cases neg : z < 0
  · have sign : withSign z r < 0 := by simp [withSign,signed,neg,nz]
    simp only [signed,decide_eq_true sign,ite_true,Int.neg_mul,← Int.natCast_mul]
    omega
  · have sign : ¬ withSign z r < 0 := by simp [withSign,signed,neg]
    simp only [signed,decide_eq_false sign,Bool.false_eq_true,ite_false,← Int.natCast_mul]
    omega

theorem error_opposite (z k : Int) (d : Nat) (other : k ≠ withSign z k.natAbs) :
    error z d k = z.natAbs + grid k.natAbs * d := by
  simp only [withSign,signed,decide_eq_true_eq] at other
  simp only [error,coordinate,signed,decide_eq_true_eq]
  split <;> simp only [Int.neg_mul,← Int.natCast_mul] <;> split at other <;> omega

theorem error_lower (z k : Int) (d : Nat) :
    distance z.natAbs d k.natAbs ≤ error z d k := by
  by_cases aligned : k = withSign z k.natAbs
  · exact Nat.le_of_eq ((error_same z d k.natAbs).symm.trans (congrArg (error z d) aligned.symm))
  rw [error_opposite z k d aligned]
  unfold distance
  omega

theorem Best.signed {z : Int} {d r : Nat} (hd : 0 < d) (best : Best z.natAbs d r) :
    BestSigned z d (withSign z r) := by
  refine ⟨by rw [abs_withSign]; exact best.1,?_⟩
  intro k hk diff
  rw [error_same,abs_withSign,parity,parity]
  by_cases same : k.natAbs = r
  · have other : k ≠ withSign z k.natAbs := by rwa [same]
    have kr : r ≠ 0 := by
      intro h
      rw [h] at same diff
      simp [withSign,Number.signed] at diff
      omega
    have zn : z.natAbs ≠ 0 := by
      intro h
      have prefer := best.2 0 (Nat.zero_le _) (Ne.symm kr)
      simp [preferred,distance,grid_zero,h] at prefer
    have mag : 0 < grid r := by
      have := grid_strict (Nat.pos_of_ne_zero kr)
      rw [grid_zero] at this
      exact this
    have pos := Nat.mul_pos mag hd
    rw [error_opposite z k d other,same]
    left
    unfold distance
    omega
  have prefer := best.2 k.natAbs hk same
  have bound := error_lower z k d
  unfold preferred at prefer
  omega

/-- Use the input's sign when zero is chosen. In particular an exact
mathematical zero becomes +0 while a negative underflow becomes -0. -/
def materialize (z k : Int) : Number :=
  let neg := decide (k < 0 ∨ (k = 0 ∧ z < 0))
  if h : k.natAbs < limit then .finite neg ⟨k.natAbs,h⟩ else .inf neg

theorem sign_selected (z : Int) (r : Nat) :
    decide (withSign z r < 0 ∨ (withSign z r = 0 ∧ z < 0)) = decide (z < 0) := by
  simp only [withSign,signed,decide_eq_true_eq]
  have eq : (if z < 0 then -(r : Int) else (r : Int)) < 0 ∨
      ((if z < 0 then -(r : Int) else (r : Int)) = 0 ∧ z < 0) ↔ z < 0 := by
    split <;> omega
  simp only [eq]

theorem materialize_rank (z : Int) (d : Nat) (hd : 0 < d) :
    materialize z (withSign z (min (rank z.natAbs d) limit)) =
      roundTicks (decide (z < 0)) z.natAbs d hd := by
  unfold materialize
  simp only [sign_selected,abs_withSign]
  change _ = if h : rank z.natAbs d < limit then
      finite (decide (z < 0)) ⟨rank z.natAbs d,h⟩ else inf (decide (z < 0))
  by_cases fits : rank z.natAbs d < limit
  · rw [Nat.min_eq_left (Nat.le_of_lt fits)]
  · rw [Nat.min_eq_right (Nat.le_of_not_gt fits),dite_eq_right (Nat.lt_irrefl _),
        dite_eq_right fits]

end Rounding
open Rounding

/-- The Number value for an exact rational a/d, as defined in ECMA-262,
The Number Type. Quantification covers *both signs*, all finite binary64
values excluding negative zero, and both overflow endpoints. -/
def NumberFor (a : Int) (d : Nat) (result : Number) : Prop :=
  0 < d ∧ ∃ k : Int, BestSigned (a * scale) d k ∧ materialize (a * scale) k = result

theorem NumberFor.unique {a : Int} {d : Nat} {x y : Number}
    (hx : NumberFor a d x) (hy : NumberFor a d y) : x = y := by
  obtain ⟨_,k,hk,rfl⟩ := hx
  obtain ⟨_,j,hj,rfl⟩ := hy
  rw [hk.unique hj]

theorem roundTicks_correct (z : Int) (d : Nat) (hd : 0 < d) :
    ∃ k : Int, BestSigned z d k ∧
      materialize z k = roundTicks (decide (z < 0)) z.natAbs d hd :=
  ⟨_, (rank_best z.natAbs d hd).signed hd, materialize_rank z d hd⟩

theorem rational_correct (a : Int) (d : Nat) (hd : 0 < d) :
    NumberFor a d (roundTicks (decide (a < 0)) (a.natAbs * scale) d hd) := by
  have hp : 0 < (scale : Int) := by have : 0 < scale := Nat.pow_pos (by decide); omega
  have h : a * (scale : Int) < 0 ↔ a < 0 := by
    constructor
    · intro neg
      exact Int.lt_of_not_ge (fun ha => Int.not_le_of_gt neg (Int.mul_nonneg ha (Int.le_of_lt hp)))
    · exact fun ha => Int.mul_neg_of_neg_of_pos ha hp
  have correct := roundTicks_correct (a * (scale : Int)) d hd
  simp only [Int.natAbs_mul,Int.natAbs_natCast,h] at correct
  exact ⟨hd,correct⟩

theorem ofInt_correct (z : Int) : NumberFor z 1 (ofInt z) := rational_correct z 1 (by decide)

theorem rational_iff (a : Int) (d : Nat) (hd : 0 < d) (x : Number) :
    NumberFor a d x ↔ roundTicks (decide (a < 0)) (a.natAbs * scale) d hd = x := by
  have h := rational_correct a d hd
  exact ⟨fun proof => h.unique proof,fun e => e ▸ h⟩

/-- Characterize overflow by comparison with the exact midpoint from the
largest finite magnitude to 2¹⁰²⁴. At equality the even endpoint wins. -/
theorem roundTicks_inf_iff (neg : Bool) (n d : Nat) (hd : 0 < d) :
    roundTicks neg n d hd = inf neg ↔
      (grid (limit-1) + grid limit) * d ≤ 2*n := by
  have best := rank_best n d hd
  have top : 0 < limit := by decide
  have edge := Nat.mul_lt_mul_of_pos_right
    (grid_strict (show limit-1 < limit by omega)) hd
  have even : limit % 2 = 0 := by decide
  rw [Nat.add_mul]
  change (if h : rank n d < limit then finite neg ⟨rank n d,h⟩ else inf neg) = _ ↔ _
  split
  next fits =>
    rw [Nat.min_eq_left (Nat.le_of_lt fits)] at best
    have chosen := best.2 limit (Nat.le_refl _) (Ne.symm (Nat.ne_of_lt fits))
    have lower := Nat.mul_le_mul_right d (grid_mono (show rank n d ≤ limit - 1 by omega))
    unfold preferred distance at chosen
    constructor
    · intro h; contradiction
    · intro; exfalso; omega
  next overflow =>
    rw [Nat.min_eq_right (Nat.le_of_not_gt overflow)] at best
    have chosen := best.2 (limit-1) (by omega) (by omega)
    unfold preferred distance at chosen
    exact ⟨fun _ => by omega,fun _ => rfl⟩

/-- Rounding down to signed zero includes the exact midpoint between
zero and the least positive subnormal. -/
theorem roundTicks_zero_iff (neg : Bool) (n d : Nat) (hd : 0 < d) :
    roundTicks neg n d hd = finite neg 0 ↔ 2*n ≤ d := by
  have best := rank_best n d hd
  have one : 1 ≤ limit := by decide
  have grid_one : grid 1 = 1 := by decide
  constructor
  · intro result
    have eq : rank n d = 0 := by
      change (if h : rank n d < limit then finite neg ⟨rank n d,h⟩ else inf neg) = _ at result
      split at result
      · exact congrArg Fin.val (Number.finite.inj result).2
      contradiction
    rw [eq,Nat.min_eq_left (Nat.zero_le _)] at best
    have chosen := best.2 1 one (by decide)
    unfold preferred distance at chosen
    rw [grid_zero,grid_one,Nat.zero_mul,Nat.one_mul] at chosen
    omega
  · intro small
    have b : Best n d 0 := by
      apply best_low hd one
      · rw [grid_zero,Nat.zero_mul]; omega
      · rw [grid_one,Nat.one_mul]; omega
      · unfold preferred distance
        rw [grid_zero,grid_one,Nat.zero_mul,Nat.one_mul]
        omega
    have eq : rank n d = 0 := by have := best.unique b; omega
    have fits : rank n d < limit := by omega
    change (if h : rank n d < limit then finite neg ⟨rank n d,h⟩ else inf neg) = _
    rw [dite_eq_left fits]
    exact congrArg (finite neg) (Fin.ext eq)

end Ecma262.Number
