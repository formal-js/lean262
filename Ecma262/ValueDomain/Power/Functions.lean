module

public import Ecma262.ValueDomain.Power.Hyperbolic

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.ValueDomain.Functions
open Math (Unary)
set_option exponentiation.threshold 2200

/-- The thirteen unary operations here are specified in terms of real
powers, roots, exponentials, logarithms and hyperbolic functions. -/
def supported : Unary → Bool
  | .acosh | .asinh | .atanh | .cbrt | .cosh | .exp | .expm1 | .log | .log1p
  | .log2 | .log10 | .sinh | .tanh => true
  | .acos | .asin | .atan | .cos | .sin | .tan => false

/-- The unrounded mathematical result on the appropriate real domain.
The exceptional Number cases are evaluated separately by decideUnary. -/
inductive Ideal : Unary → Real → Real → Prop where
  | acosh (x : Real) (p : 1 ≤ x) : Ideal .acosh x (x.acosh p)
  | asinh (x : Real) : Ideal .asinh x x.asinh
  | atanh (x : Real) (l : -1 < x) (u : x < 1) : Ideal .atanh x (x.atanh l u)
  | cbrt (x : Real) : Ideal .cbrt x x.cbrt
  | cosh (x : Real) : Ideal .cosh x x.cosh
  | exp (x : Real) : Ideal .exp x x.exp
  | expm1 (x : Real) : Ideal .expm1 x (x.exp - 1)
  | log (x : Real) (p : 0 < x) : Ideal .log x (x.ln p)
  | log1p (x : Real) (p : 0 < 1+x) : Ideal .log1p x ((1+x).ln p)
  | log2 (x : Real) (p : 0 < x) : Ideal .log2 x (x.log2 p)
  | log10 (x : Real) (p : 0 < x) : Ideal .log10 x (x.log10 p)
  | sinh (x : Real) : Ideal .sinh x x.sinh
  | tanh (x : Real) : Ideal .tanh x x.tanh

theorem Ideal.unique {op : Unary} {x y z : Real} (a : Ideal op x y) (b : Ideal op x z) :
    y = z := by cases a <;> cases b <;> rfl

theorem finite_input {op : Unary} (ok : supported op = true) {n : Number} {r : Math.Request}
    (run : Math.decideUnary op n = .external r) : ∃ s m, n = .finite s m := by
  cases n with
  | finite s m => exact ⟨s,m,rfl⟩
  | nan => rw [Math.nan_propagates] at run; contradiction
  | inf s =>
    cases op <;> cases s <;> first | contradiction | revert run; decide

private theorem nonneg_one {s : Bool} {m : Magnitude}
    (h : Math.decideUnary .acosh (.finite s m) = .external r) : 1 ≤ finite s m := by
  have no : (Number.finite s m).lessThan .one ≠ some true := by
    intro e
    simp [Math.decideUnary,Number.isNaN,e] at h
    split at h <;> contradiction
  have p : ¬finite s m < 1 := by
    intro lt
    exact no ((number_lt_iff ..).mpr ⟨.finite (finite s m),.finite 1,
      (extended_finite ..).mpr (finite_value ..),
      (extended_finite ..).mpr (show mathematical (.number .one) = some (.ofInt 1) by
        rw [show Number.one = Number.ofInt 1 by decide +kernel];exact ofInt_representable 1 (by decide)),lt⟩)
  exact Classical.byContradiction (fun e => p ((Real.lt_iff_not_le ..).mpr e))


private theorem atanh_range {s : Bool} {m : Magnitude}
    (h : Math.decideUnary .atanh (.finite s m) = .external r) :
    -1 < finite s m ∧ finite s m < 1 := by
  let k : Magnitude := 0x3ff0000000000000
  have one : Number.ticks k = Number.scale := by decide
  have small : Number.ticks m < Number.scale := by
    apply Nat.lt_of_not_ge
    intro large
    rcases Nat.eq_or_lt_of_le large with e|e
    · have eq := Number.ticks_injective (one.trans e)
      subst m
      simp [Math.decideUnary,Number.isNaN,Math.absValue,show Number.finite false k = .one from rfl] at h
      split at h <;> contradiction
    have outside : Number.one.lessThan (.finite false m) = some true := by
      change some (decide ((Number.ticks k:Int) < Number.ticks m)) = some true
      rw [one]; simp [e]
    simp [Math.decideUnary,Number.isNaN,Math.absValue,outside] at h
    split at h <;> contradiction
  have minus : -(1:Real) = Real.ofInt (-1) := (Real.ofInt_neg 1).symm
  rw [minus,show (1:Real) = Real.ofInt 1 from rfl]
  simp only [finite,Number.numerator,Real.ofInt,Real.ofTicks,Real.boundary_order,
    Int.neg_mul,Int.one_mul]
  cases s <;> simp only [Number.signed,Bool.false_eq_true,ite_false,ite_true] <;> omega

private theorem log1p_domain {s : Bool} {m : Magnitude}
    (h : Math.decideUnary .log1p (.finite s m) = .external r) : 0 < 1 + finite s m := by
  let k : Magnitude := 0x3ff0000000000000
  have one : Number.ticks k = Number.scale := by decide
  have lower : -(Number.scale:Int) < Number.numerator s m := by
    cases s
    · simp [Number.numerator,Number.signed];have := Real.scale_pos;omega
    simp only [Number.numerator,Number.signed,ite_true]
    apply Int.lt_of_not_ge
    intro ge
    rcases Nat.eq_or_lt_of_le (show Number.scale ≤ Number.ticks m by omega) with e|e
    · have eq := Number.ticks_injective (one.trans e)
      subst m
      have a : Number.finite true k = Number.one.unaryMinus := rfl
      simp [Math.decideUnary,Number.isNaN,a] at h
      split at h <;> contradiction
    have lt : (Number.finite true m).lessThan Number.one.unaryMinus = some true := by
      change some (decide (-(Number.ticks m:Int) < -(Number.ticks k:Int))) = some true
      rw [one];simp [e]
    simp [Math.decideUnary,Number.isNaN,lt] at h
    split at h <;> first | contradiction | (split at h <;> contradiction)
  have neg : -(1:Real) < finite s m := by
    rw [show -(1:Real) = Real.ofInt (-1) from (Real.ofInt_neg 1).symm]
    simp only [finite,Real.ofInt,Real.ofTicks,Real.boundary_order,Int.neg_mul,Int.one_mul]
    omega
  have z := (Real.add_lt_add_iff _ _ 1).mpr neg
  rwa [Real.neg_add,Real.add_comm] at z

private theorem log_domain {s : Bool} {m : Magnitude} {op : Unary}
    (kind : op = .log ∨ op = .log2 ∨ op = .log10)
    (h : Math.decideUnary op (.finite s m) = .external r) : 0 < finite s m := by
  cases s
  · by_cases e : m = 0
    · subst m; rcases kind with rfl|rfl|rfl <;> contradiction
    exact SquareRoot.input_pos m e
  rcases kind with rfl|rfl|rfl <;>
    simp [Math.decideUnary,Number.isNaN,Math.negative] at h <;>
    split at h <;> first | contradiction | (split at h <;> contradiction)

def Target (op : Unary) (n : Number) (z : Real) : Prop :=
  ∃ x, mathematical (.number n) = some x ∧ Ideal op x z

theorem Target.unique {op : Unary} {n : Number} {z w : Real}
    (a : Target op n z) (b : Target op n w) : z = w := by
  obtain ⟨x,v,h⟩ := a
  obtain ⟨y,u,k⟩ := b
  cases Option.some.inj (v.symm.trans u)
  exact h.unique k

theorem delegated {op : Unary} (ok : supported op = true) {n : Number} {r : Math.Request}
    (run : Math.decideUnary op n = .external r) :
    ∃ z, Target op n z := by
  obtain ⟨s,m,rfl⟩ := finite_input ok run
  suffices ∃ z, Ideal op (finite s m) z by
    obtain ⟨z,h⟩ := this
    exact ⟨z,_,finite_value ..,h⟩
  cases op with
  | acosh => exact ⟨_,.acosh _ (nonneg_one run)⟩
  | asinh => exact ⟨_,.asinh _⟩
  | atanh => have q := atanh_range run; exact ⟨_,.atanh _ q.1 q.2⟩
  | cbrt => exact ⟨_,.cbrt _⟩
  | cosh => exact ⟨_,.cosh _⟩
  | exp => exact ⟨_,.exp _⟩
  | expm1 => exact ⟨_,.expm1 _⟩
  | log => exact ⟨_,.log _ (log_domain (.inl rfl) run)⟩
  | log1p => exact ⟨_,.log1p _ (log1p_domain run)⟩
  | log2 => exact ⟨_,.log2 _ (log_domain (.inr (.inl rfl)) run)⟩
  | log10 => exact ⟨_,.log10 _ (log_domain (.inr (.inr rfl)) run)⟩
  | sinh => exact ⟨_,.sinh _⟩
  | tanh => exact ⟨_,.tanh _⟩
  | _ => contradiction

theorem request {op : Unary} (ok : supported op = true) {n : Number} {r : Math.Request}
    (run : Math.decideUnary op n = .external r) : r = .function op n := by
  obtain ⟨s,m,rfl⟩ := finite_input ok run
  cases op <;> first | contradiction | simp [Math.decideUnary,Number.isNaN,Number.isFinite] at run
  all_goals
    repeat' split at run
    all_goals first | contradiction | exact (Math.Decision.external.inj run).symm | exact run.symm

open Ecma262.Runtime in
theorem runtime_delegated (realm : Realm) (op : Math.Unary) (ok : supported op=true)
    (n : Number) (r : Math.Request) (run : Math.decideUnary op n = .external r) (extra : List Value) :
    (∃ z, Target op n z) ∧ r = .function op n ∧
      mathMethod realm (.unary op) (.number n :: extra) =
        .done (.number (realm.mathPolicy.approximate (.unary op n) r run)) := by
  refine ⟨delegated ok run,request ok run,?_⟩
  change Program.done (Value.number (realm.mathPolicy.resolve (.unary op n))) = _
  rw [MathPolicy.resolve_external _ (.unary op n) (req := r) run]

end Ecma262.ValueDomain.Functions
