module

public import Ecma262.ValueDomain.Power.Constants
public import Ecma262.ValueDomain.Power.Functions
public import Ecma262.ValueDomain.Power.Intervals

@[expose] public section

namespace Ecma262.ValueDomain.PowerAudit
open Number
set_option exponentiation.threshold 2200

/-- Mathematical predicates in Number::exponentiate. The extended
comparison includes positive infinity. Neither exponent parity nor
integrality is defined by truncating the input. -/
def Positive (y : Number) : Prop :=
  ∃ v, extended (.number y) = some v ∧ ExtendedReal.finite 0 < v

def Odd (y : Number) : Prop :=
  ∃ i : Int, mathematical (.number y) = some (Real.ofInt i) ∧ i % 2 = 1

def Integral (y : Number) : Prop :=
  ∃ i : Int, mathematical (.number y) = some (Real.ofInt i)

theorem positive (y : Number) : Number.Power.positive y = true ↔ Positive y := by
  rw [← Number.Power.positive_iff,beq_iff_eq,number_lt_iff]
  have z : extended (.number Number.zero) = some (.finite 0) :=
    (extended_finite ..).mpr (signed_zero false)
  simp only [Positive,z,Option.some.injEq]
  constructor
  · rintro ⟨_,v,rfl,h⟩;exact ⟨v,h⟩
  rintro ⟨v,h⟩;exact ⟨_,v,rfl,h⟩

theorem odd (y : Number) : Number.Power.OddIntegral y ↔ Odd y := by
  cases y with
  | finite s m =>
    rw [Power.odd (finite_value s m)]
    simp only [Odd,finite_value,Option.some.injEq]
  | nan | inf => simp [Power.OddIntegral,Odd,mathematical]

theorem integral (y : Number) : Number.Power.Integral y ↔ Integral y :=
  (Number.Power.integral_iff y).symm.trans (ValueDomain.integral_iff y)

theorem negative (s : Bool) (m : Magnitude) :
    signed s (ticks m) < 0 ↔ finite s m < (0 : Real) := by
  change _ ↔ Real.boundary (2*signed s (ticks m)) < Real.boundary 0
  rw [Real.boundary_order]
  omega

theorem absolute (s : Bool) (m : Magnitude) :
    (finite s m).abs = Real.ofTicks (ticks m) :=
  Option.some.inj (MathAudit.abs_finite s m).symm

theorem greater (s : Bool) (m : Magnitude) :
    ticks m > scale ↔ 1 < (finite s m).abs := by
  rw [absolute]
  change _ ↔ Real.boundary (2*(1*scale:Int)) < Real.boundary (2*(ticks m:Int))
  rw [Real.boundary_order]
  omega

theorem unit (s : Bool) (m : Magnitude) :
    ticks m = scale ↔ (finite s m).abs = 1 := by
  rw [absolute]
  change _ ↔ Real.ofTicks (ticks m) = Real.ofTicks (1*scale)
  rw [Real.ofTicks_inj]
  omega

open Classical in
/-- The exceptional results literally distinguish the signs of zero,
even when the mathematical values of the operands are identical.
The sole delegated branch carries the original operands. -/
noncomputable def steps (x y : Number) : Number.Power :=
  if y = .nan then .exact .nan
  else if y = .zero ∨ y = .negZero then .exact .one
  else match x with
  | .nan => .exact .nan
  | .inf false => .exact (if Positive y then .inf false else .zero)
  | .inf true =>
    if Positive y then .exact (if Odd y then .inf true else .inf false)
    else .exact (if Odd y then .negZero else .zero)
  | .finite s m =>
    if m = 0 then
      if !s then .exact (if Positive y then .zero else .inf false)
      else if Positive y then .exact (if Odd y then .negZero else .zero)
      else .exact (if Odd y then .inf true else .inf false)
    else if y = .inf false then
      if 1 < (finite s m).abs then .exact (.inf false)
      else if (finite s m).abs = 1 then .exact .nan else .exact .zero
    else if y = .inf true then
      if 1 < (finite s m).abs then .exact .zero
      else if (finite s m).abs = 1 then .exact .nan else .exact (.inf false)
    else if finite s m < (0 : Real) ∧ ¬ Integral y then .exact .nan
    else .approximate x y

theorem all_cases (x y : Number) : x.exponentiate y = steps x y := by
  classical
  rw [Number.Power.all_cases]
  cases x with
  | nan => rfl
  | inf s => cases s <;> simp only [Number.Power.steps,steps,positive,odd]
  | finite s m =>
    simp only [Number.Power.steps,steps,positive,odd,← greater,← unit,← negative,integral]

theorem assert_finite {x : Number} (nn : x ≠ .nan)
    (p : x ≠ .inf false) (q : x ≠ .inf true) (z : x ≠ .zero) (nz : x ≠ .negZero) :
    ∃ a, mathematical (.number x) = some a ∧ a ≠ 0 := by
  cases x with
  | finite s m =>
    refine ⟨_,finite_value ..,finite_ne s m ?_⟩
    rintro rfl
    cases s <;> contradiction
  | inf s => cases s <;> contradiction
  | nan => contradiction

inductive Exceptional : Number → Prop where
  | nan : Exceptional .nan
  | one : Exceptional .one
  | inf (s : Bool) : Exceptional (.inf s)
  | zero (s : Bool) : Exceptional (.finite s 0)

theorem exact_range {x y n : Number} (h : steps x y = .exact n) : Exceptional n := by
  cases x
  case inf s => cases s <;> simp only [steps] at h <;> (repeat' split at h) <;> cases h <;> constructor
  all_goals simp only [steps] at h
  all_goals
    repeat' split at h
    all_goals cases h <;> constructor

theorem request (x y a b : Number) :
    steps x y = .approximate a b ↔ (∃ z, Power.Ideal x y z) ∧ x = a ∧ y = b := by
  rw [← all_cases,Power.request_ideal]

/-- Either all implementations return the exact prescribed Number,
or the final step has a unique mathematical target. -/
theorem alternatives (x y : Number) :
    (∃ n, Exceptional n ∧ (∀ f, Power.result f x y = n) ∧ ¬ ∃ z, Power.Ideal x y z) ∨
    (∃ z, Power.Ideal x y z ∧ (∀ w, Power.Ideal x y w → z = w) ∧
      ∀ f, Power.result f x y = f x y) := by
  cases run : steps x y with
  | exact n =>
    refine .inl ⟨n,exact_range run,fun f => ?_,fun a => ?_⟩
    · rw [Power.result,← Power.all_cases,all_cases,run];rfl
    have clash := (request x y x y).mpr ⟨a,rfl,rfl⟩
    rw [run] at clash;contradiction
  | approximate a b =>
    obtain ⟨⟨z,h⟩,rfl,rfl⟩ := (request ..).mp run
    exact .inr ⟨z,h,fun _ => h.unique,Power.result_of_eligible x y
      ((Power.eligible_exists ..).mpr ⟨_,h⟩)⟩

noncomputable def result (policy : Number.Power.Policy) (x y : Number) :=
  Number.Power.resolve policy (steps x y)

theorem result_eq (policy : Number.Power.Policy) (x y : Number) :
    Power.result policy x y = result policy x y := by
  rw [Power.result,← Power.all_cases,all_cases,result]

open Ecma262.Runtime

/-- Number exponentiation uses this same real-valued case split for
the operator and built-in. Operator BigInt and mixed branches remain
separate. -/
noncomputable def numeric (policy : Number.Power.Policy) : Numeric → Numeric → Program Value
  | .number x, .number y => .done (.number (result policy x y))
  | .bigint x, .bigint y =>
    if y < 0 then .raise .rangeError else .done (.bigint (x ^ y.toNat))
  | _,_ => .raise .typeError

theorem dispatch (f : Number.Power.Policy) (a b : Numeric) :
    Runtime.Power.dispatch f a b = numeric f a b := by
  cases a <;> cases b <;> try rfl
  · rw [Runtime.Power.dispatch,numeric,result_eq]
  rename_i x y
  rw [Runtime.Power.dispatch,numeric,← BigInt.power_steps,BigInt.exponentiate]
  by_cases h : y < 0 <;> simp [h]

theorem operator (r : Realm) (x y : Value) :
    binaryResult r x .pow y = (do
      let a ← interpret (toNumeric r.options x)
      let b ← interpret (toNumeric r.options y)
      numeric r.power a b) := by
  rw [Runtime.Power.operator_dispatch]
  simp only [Runtime.Power.operatorProgram,dispatch]

theorem math (r : Realm) (args : List Value) :
    mathMethod r .pow args = (do
      let a ← interpret (toNumber r.options (argument args 0))
      let b ← interpret (toNumber r.options (argument args 1))
      return .number (result r.power a b)) := by
  rw [Runtime.Power.math_dispatch]
  simp only [Runtime.Power.mathProgram,result_eq]

theorem same (r : Realm) (x y : Number) (extra : List Value) :
    binaryResult r (.number x) .pow (.number y) = .done (.number (result r.power x y)) ∧
    mathMethod r .pow (.number x :: .number y :: extra) = .done (.number (result r.power x y)) := by
  rw [← result_eq]
  exact Runtime.Power.same_number_result _ _ _ _

end Ecma262.ValueDomain.PowerAudit
