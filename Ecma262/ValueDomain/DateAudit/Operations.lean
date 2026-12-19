module

public import Ecma262.TimeValues
public import Ecma262.ValueDomain.Sqrt.Exact

@[expose] public section

namespace Ecma262.ValueDomain.DateAudit
open Date
open Number (ticks scale)
set_option exponentiation.threshold 2200

/-- Rounding an integer to binary64 can overflow or discard low-order
integer bits, but a finite result still represents a whole number. -/
theorem integer_round (z : Int) (h : (Number.ofInt z).isFinite) :
    (Number.ofInt z).isIntegral := by
  by_cases small : z.natAbs ≤ 2^53
  · exact (Exact.finite_int _ small).2.1
  unfold Number.ofInt Number.roundTicks at h ⊢
  dsimp only at h ⊢
  split
  next lt =>
    let m : Magnitude := ⟨_,lt⟩
    have best : Number.Rounding.Best (z.natAbs * scale) 1 m.val :=
      Index.rounded_best (by decide) _ (by unfold Number.roundTicks; dsimp only; rw [dite_eq_left lt])
    have large : 2^53 * scale ≤ ticks m := by
      obtain ⟨k,atEdge⟩ := Index.representable (2^53) (Nat.le_refl _)
      apply Nat.le_of_not_lt
      intro fail
      apply Index.no_between best k
      right
      rw [Nat.mul_one,Nat.mul_one,atEdge]
      exact ⟨fail,Nat.mul_le_mul_right _ (by omega)⟩
    exact (Number.Power.integral_iff _).mpr (Number.Power.large_even _ m large).1
  next lt => rw [dite_eq_right lt] at h;contradiction

theorem integer_add {x y : Number} (hx : x.isIntegral) (hy : y.isIntegral)
    (f : (x.add y).isFinite) : (x.add y).isIntegral := by
  cases x with
  | nan | inf => contradiction
  | finite s m =>
    cases y with
    | nan | inf => contradiction
    | finite t n =>
      have a := Option.some.inj ((finite_value s m).symm.trans (integral_value _ hx))
      have b := Option.some.inj ((finite_value t n).symm.trans (integral_value _ hy))
      rw [number_add,a,b,← Real.ofInt_add,Real.toNumber_ofInt] at f ⊢
      split at f <;> split
      all_goals first | rfl | contradiction | exact integer_round _ f

theorem rounded_add (a b : Int)
    (f : ((Number.ofInt a).add (.ofInt b)).isFinite) :
    ((Number.ofInt a).add (.ofInt b)).isIntegral := by
  have finite_inputs (x y : Number) (h : (x.add y).isFinite) : x.isFinite ∧ y.isFinite := by
    cases x <;> cases y <;> first | contradiction | exact ⟨rfl,rfl⟩ |
      (rw [Number.add] at h; split at h <;> contradiction)
  have g := finite_inputs _ _ f
  exact integer_add (integer_round _ g.1) (integer_round _ g.2) f

/-- MakeTime and MakeDate are specified with the numbered steps of
Number::multiply, which agree with the IEEE operation they use. -/
theorem steps_product (x y : Number) : x.multiply y = x.multiplySteps y :=
  (Number.multiply_steps_eq x y).symm

/-- MakeDate with finite inputs, including overflow in the product
and cancellation during addition. No TimeClip is inserted. -/
theorem makeDate_steps (d t : Number) (hd : d.isFinite) (ht : t.isFinite) :
    let v := (d.multiplySteps (.ofInt 86400000)).add t
    makeDate d t = if v.isFinite then v else .nan := by
  simp [makeDate,hd,ht,steps_product]

def makeTimeSteps (h m s ms : Int) :=
  let mul := fun x k => (Number.ofInt x).multiplySteps (.ofInt k)
  (((mul h 3600000).add (mul m 60000)).add (mul s 1000)).add (.ofInt ms)

/-- Truncation applies to each argument before scaling. Additions
round in the specified order, including inputs outside clock ranges. -/
theorem makeTime_steps {h m s ms : Number} {a b c d : Real}
    (ha : mathematical (.number h) = some a) (hb : mathematical (.number m) = some b)
    (hc : mathematical (.number s) = some c) (hd : mathematical (.number ms) = some d) :
    makeTime h m s ms = makeTimeSteps a.truncate b.truncate c.truncate d.truncate := by
  have f (x : Number) {v : Real} (p : mathematical (.number x) = some v) : x.isFinite := by
    cases x <;> first | rfl | contradiction
  simp only [makeTime,f _ ha,f _ hb,f _ hc,f _ hd,Bool.and_self,ite_true,
    intForBits_truncate _ _ ha,intForBits_truncate _ _ hb,intForBits_truncate _ _ hc,
    intForBits_truncate _ _ hd,makeTimeSteps]
  simp only [steps_product]

theorem makeFullYear_steps {n : Number} {x : Real} (h : mathematical (.number n) = some x) :
    makeFullYear n =
      if 0 ≤ x.truncate ∧ x.truncate ≤ 99 then
        (Number.ofInt 1900).add (.ofInt x.truncate)
      else .ofInt x.truncate := by
  have f : n.isFinite := by cases n <;> first | rfl | contradiction
  simp only [makeFullYear,f,intForBits_truncate _ _ h,Bool.not_true,Bool.false_eq_true,ite_false]
  split
  · rw [Exact.add _ _ (by decide) (by omega)]
  rfl

open Classical in
theorem timeClip_steps {n : Number} {x : Real} (h : mathematical (.number n) = some x) :
    timeClip n = if Real.ofInt 8640000000000000 < x.abs then .nan
      else (Real.ofInt x.truncate).toNumber := by
  rw [Real.toNumber_ofInt,← intForBits_truncate _ _ h]
  cases n with
  | nan | inf => contradiction
  | finite s m =>
    obtain rfl := Option.some.inj ((finite_value s m).symm.trans h)
    have e := Option.some.inj ((MathAudit.abs_finite s m).symm.trans (finite_value false m))
    rw [e,timeClip,Number.intForBits]
    have lt : Real.ofInt 8640000000000000 < finite false m ↔
        ticks m > 8640000000000000 * scale := by
      change Real.ofTicks (8640000000000000*scale) < Real.ofTicks (ticks m) ↔ _
      rw [Real.ofTicks,Real.ofTicks,Real.boundary_order]
      omega
    simp only [lt]
end Ecma262.ValueDomain.DateAudit
