module

public import Ecma262.ValueDomain.Sqrt.Integer
public import Ecma262.ValueDomain.Interval

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.ValueDomain.MathAudit
open Number (signed ticks)
set_option exponentiation.threshold 2200

theorem abs_finite (s : Bool) (m : Magnitude) :
    mathematical (.number (Math.absValue (.finite s m))) = some (finite s m).abs := by
  rw [finite,IntegerRounding.ticks_abs]
  have h : ((Number.numerator s m).natAbs : Int) = ↑(ticks m) := by
    cases s <;> simp [Number.numerator,signed]
  rw [h]
  rfl

theorem sign_zero (s : Bool) : Math.signValue (.finite s 0) = .finite s 0 := by
  cases s <;> rfl

theorem sign_finite (s : Bool) (m : Magnitude) (h : m ≠ 0) :
    Math.signValue (.finite s m) = if s then Number.one.unaryMinus else Number.one := by
  have := Number.ticks_positive m h
  cases s <;> simp [Math.signValue,Number.isZero,Number.isNaN,Number.lessThan,
    Number.zero,Number.ticks_zero,signed,h] <;> omega

/-- The finite branch of the precise sum after an arbitrary prefix
which has reached the finite state. This sum is taken in the exact
real domain and is rounded only after all terms have been processed. -/
noncomputable def realSum : List (Bool × Magnitude) → Real
  | [] => 0
  | (s,m)::xs => finite s m + realSum xs

theorem sum_ticks (xs : List (Bool × Magnitude)) :
    realSum xs = Real.ofTicks (xs.map (fun p => signed p.1 (ticks p.2))).sum := by
  induction xs with
  | nil => rfl
  | cons head xs ih =>
    cases head
    rw [realSum,ih,finite,Real.ticks_add,List.map_cons,List.sum_cons]

def sumStep (a : Math.Sum) (p : Bool × Magnitude) := a.accumulate (.finite p.1 p.2)

theorem sum_after_finite (z : Int) (xs : List (Bool × Magnitude)) :
    (xs.foldl sumStep (.finite z)).finish = (Real.ofTicks z + realSum xs).toNumber := by
  rw [sum_ticks,Real.ticks_add,Real.toNumber_ofTicks]
  unfold sumStep
  rw [Math.sum_finite_exact]
  rfl

/-- Exact value of the accumulator for any finite sequence. In
particular, an empty input or an all-negative-zero input stays −0.
After the first other term the sign of a zero sum is positive. -/
theorem sum_finite (xs : List (Bool × Magnitude)) :
    (xs.foldl sumStep .minusZero).finish =
      if xs.all (fun p => p.1 && p.2 == 0) then .negZero else (realSum xs).toNumber := by
  induction xs with
  | nil => rfl
  | cons head xs ih =>
    obtain ⟨s,m⟩ := head
    rw [List.foldl_cons,List.all_cons,realSum]
    by_cases h : s && m == 0
    · have a : s = true ∧ m = 0 := by simpa using h
      obtain ⟨rfl,rfl⟩ := a
      have e : finite true 0 = 0 := by
        exact Option.some.inj (signed_zero true)
      rw [e,Real.zero_add]
      exact ih
    have e : sumStep .minusZero (s,m) = Math.Sum.finite (signed s (ticks m)) := by
      simp only [sumStep,Math.Sum.accumulate,ite_eq_right h]
    rw [e,sum_after_finite]
    simp [h,finite,Number.numerator]

theorem sum_signed_zero (xs : List (Bool × Magnitude))
    (h : (xs.all (fun p => p.1 && p.2 == 0)) = false) (e : realSum xs = 0) :
    (xs.foldl sumStep .minusZero).finish = .zero := by
  rw [sum_finite,h,e,show (0:Real) = Real.ofInt 0 from rfl,Real.toNumber_ofInt]
  rfl


private theorem both_zero (a b : Number) (h : a.isZero && b.isZero) :
    (a = .negZero ∨ a = .zero) ∧ (b = .negZero ∨ b = .zero) := by
  have z (x : Number) (e : x.isZero) : x = .negZero ∨ x = .zero := by
    cases x with
    | finite s m =>
      simp [Number.isZero] at e
      cases s <;> simp [Number.negZero,Number.zero,e]
    | _ => contradiction
  exact ⟨z a (Bool.and_eq_true_iff.mp h).1,z b (Bool.and_eq_true_iff.mp h).2⟩

def above (high : Bool) (a b : Number) : Prop :=
  if high then Interval.numberLT a b else Interval.numberLT b a

def choose (high : Bool) (a b : Number) := if high then Math.greater a b else Math.lesser a b

open Classical in
/-- The two selectors follow the interval order, including the strict
ordering of the two zeros, and propagate NaN on either side. -/
theorem choose_spec (high : Bool) (a b : Number) :
    choose high a b = if a = .nan ∨ b = .nan then .nan
      else if above high a b then b else a := by
  have n (x : Number) : x.isNaN = true ↔ x = .nan := by cases x <;> simp [Number.isNaN]
  by_cases z : a.isZero && b.isZero
  · obtain ⟨x|x,y|y⟩ := both_zero a b z <;> subst a <;> subst b <;> cases high <;>
      simp [choose,Math.greater,Math.lesser,above,Interval.numberLT,Number.lessThan,Number.zero,
        Number.negZero,Number.ticks_zero,Number.isNaN,Number.isZero,signed]
  have z1 : ¬ (a = .negZero ∧ b = .zero) := by rintro ⟨rfl,rfl⟩;exact z rfl
  have z2 : ¬ (b = .negZero ∧ a = .zero) := by rintro ⟨rfl,rfl⟩;exact z rfl
  cases high <;> simp only [choose,Math.greater,Math.lesser,above,Interval.numberLT,
    Bool.false_eq_true,ite_false,ite_true,Bool.or_eq_true,n,ite_eq_right z,z1,z2,or_false]


theorem above_trans {high : Bool} {a b c : Number} (x : above high a b) (y : above high b c) :
    above high a c := by
  cases high
  · exact Interval.numberLT_trans y x
  exact Interval.numberLT_trans x y

theorem above_irrefl (high : Bool) (a : Number) : ¬above high a a := by
  cases high <;> exact Interval.numberLT_irrefl _

theorem choose_pair (high : Bool) (a b : Number) (na : a ≠ .nan) (nb : b ≠ .nan) :
    (choose high a b = a ∨ choose high a b = b) ∧
      ¬above high (choose high a b) a ∧ ¬above high (choose high a b) b := by
  classical
  rw [choose_spec,ite_eq_right (show ¬(a = .nan ∨ b = .nan) by simp [na,nb])]
  split
  next h =>
    exact ⟨.inr rfl,fun g => above_irrefl _ _ (above_trans h g),above_irrefl _ _⟩
  next h => exact ⟨.inl rfl,above_irrefl _ _,h⟩

theorem fold_nan (high : Bool) (a : Number) (xs : List Number) :
    xs.foldl (choose high) a = .nan ↔ .nan ∈ a::xs := by
  classical
  induction xs generalizing a with
  | nil => simp [eq_comm]
  | cons b xs ih =>
    rw [List.foldl_cons,ih,choose_spec]
    simp only [List.mem_cons]
    by_cases n : a = .nan ∨ b = .nan
    · rw [ite_eq_left n]
      rcases n with e|e <;> simp [e]
    rw [ite_eq_right n]
    split <;> grind

theorem fold_optimal (high : Bool) (a : Number) (xs : List Number) (hn : .nan ∉ a::xs) :
    let z := xs.foldl (choose high) a
    z ∈ a::xs ∧ ∀ x ∈ a::xs, ¬above high z x := by
  induction xs generalizing a with
  | nil =>
    simp only [List.foldl_nil,List.mem_singleton,forall_eq]
    exact ⟨trivial,above_irrefl _ _⟩
  | cons b xs ih =>
    have na : a ≠ .nan := fun e => hn (by rw [e]; simp)
    have nb : b ≠ .nan := fun e => hn (by rw [e]; simp)
    have ⟨mem,pairA,pairB⟩ := choose_pair high a b na nb
    have no : .nan ∉ choose high a b :: xs := by
      rcases mem with e|e <;> rw [e] <;> simp_all
    obtain ⟨picked,best⟩ := ih _ no
    let z := xs.foldl (choose high) (choose high a b)
    have le : ∀ y, ¬above high (choose high a b) y → ¬above high z y := by
      intro y notHigh g
      have inj : z ≠ .nan := mt (fold_nan ..).mp no
      have win := best _ (.head _)
      have nz : choose high a b ≠ .nan := fun e => no (by rw [e]; simp)
      rcases Interval.numberLT_total z (choose high a b) inj nz with l|e|u
      · cases high
        · exact notHigh (above_trans (high := false) l g)
        exact win l
      · exact notHigh (e ▸ g)
      · cases high
        · exact win u
        exact notHigh (above_trans (high := true) u g)
    rw [List.foldl_cons]
    constructor
    · simp only [List.mem_cons] at picked ⊢
      rcases picked with e|h
      · rw [e]; exact mem.imp_right Or.inl
      exact .inr (.inr h)
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl|rfl|h
    · exact le _ pairA
    · exact le _ pairB
    exact best _ (.tail _ h)

end Ecma262.ValueDomain.MathAudit
