module

public import Ecma262.Runtime.ArraySorting.Policy
public import Ecma262.Runtime.TypedPublic

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.TypedSorting
open ReferenceRecords OperatorsAudit
open Ecma262.Runtime.Sort
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 3000

/-- An integer embedding for the default comparison, using exact units
of 2⁻¹⁰⁷⁴. The one-unit shift on the negative side separates the two
zeros. Both infinities lie beyond all finite ranks, with NaN last. -/
def rank : Number → Int
  | .nan => 2^2099 + 1
  | .inf true => -(2^2099)
  | .inf false => 2^2099
  | .finite true m => -(Number.ticks m : Int) - 1
  | .finite false m => Number.ticks m

theorem finite_bound (m : Magnitude) : Number.ticks m < 2^2098 := by
  simp only [Number.ticks]
  split
  · have := m.isLt
    omega
  · have lt : 2^52 + m.val % 2^52 < 2^53 := by omega
    have e : m.val / 2^52 - 1 ≤ 2045 := by have := m.isLt; omega
    calc
      _ < 2^53 * 2^(m.val / 2^52 - 1) := Nat.mul_lt_mul_of_pos_right lt (by exact Nat.pow_pos (by decide))
      _ ≤ 2^53 * 2^2045 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) e)
      _ = _ := rfl

def sign (x y : Int) : Number :=
  if x < y then Number.one.unaryMinus else if x > y then .one else .zero

theorem sign_neg (x y : Int) : neg (sign x y) ↔ x < y := by
  unfold sign
  split
  · exact iff_of_true rfl (by assumption)
  split <;> exact iff_of_false (by unfold neg; decide) (by assumption)

theorem sign_pos (x y : Int) : pos (sign x y) ↔ x > y := by
  unfold sign
  split
  · exact iff_of_false (by unfold pos; decide) (by omega)
  split
  · exact iff_of_true rfl (by assumption)
  · exact iff_of_false (by unfold pos; decide) (by assumption)

theorem sign_zero (x y : Int) : zero (sign x y) ↔ x = y := by
  unfold sign
  split
  · exact iff_of_false (by unfold zero; decide) (by omega)
  split
  · exact iff_of_false (by unfold zero; decide) (by omega)
  · exact iff_of_true rfl (by omega)

private theorem finite (s t : Bool) (a b : Magnitude) :
    TypedFn.compareNumbers (.finite s a) (.finite t b) =
      sign (rank (.finite s a)) (rank (.finite t b)) := by
  have a0 : Number.ticks a = 0 ↔ a = 0 := by
    constructor
    · intro h
      by_cases yes : a = 0
      · exact yes
      · have := Number.ticks_positive a yes; omega
    · rintro rfl; rfl
  have b0 : Number.ticks b = 0 ↔ b = 0 := by
    constructor
    · intro h
      by_cases yes : b = 0
      · exact yes
      · have := Number.ticks_positive b yes; omega
    · rintro rfl; rfl
  cases s <;> cases t <;>
    simp [TypedFn.compareNumbers,Number.lessThan,Number.signed,Number.isNaN,
      Number.negZero,Number.zero,rank,sign] <;>
    (repeat' first | split | rfl | omega)

  all_goals
    exact False.elim ((by assumption : ¬(a = 0 ∧ b = 0)) ⟨a0.mp (by omega),b0.mp (by omega)⟩)

theorem numeric (x y : Number) :
    TypedFn.compareNumbers x y = sign (rank x) (rank y) := by
  cases x with
  | nan => cases y with
    | nan => decide +kernel
    | inf t => cases t <;> decide +kernel
    | finite t b =>
      have := finite_bound b
      cases t <;> simp [TypedFn.compareNumbers,Number.isNaN,rank,sign] <;>
        (repeat' first | split | rfl | omega)
  | inf s =>
    cases y with
    | nan => cases s <;> decide +kernel
    | inf t => cases s <;> cases t <;> decide +kernel
    | finite t b =>
      have := finite_bound b
      cases s <;> cases t <;>
        simp [TypedFn.compareNumbers,Number.lessThan,Number.isNaN,rank,sign] <;>
        (repeat' first | split | rfl | omega)
  | finite s a =>
    cases y with
    | nan =>
      have := finite_bound a
      cases s <;> simp [TypedFn.compareNumbers,Number.isNaN,rank,sign] <;>
        (repeat' first | split | rfl | omega)
    | inf t =>
      have := finite_bound a
      cases s <;> cases t <;>
        simp [TypedFn.compareNumbers,Number.lessThan,Number.isNaN,rank,sign] <;>
        (repeat' first | split | rfl | omega)
    | finite t b => exact finite s t a b

/-- The assertion in CompareTypedArrayElements is about both operands,
not an implicit conversion between Number and BigInt. -/
def Same (x y : Value) : Prop :=
  (∃ a b, x = .number a ∧ y = .number b) ∨
  (∃ a b, x = .bigint a ∧ y = .bigint b)

def Uniform (items : List Value) : Prop :=
  ∀ x ∈ items, ∀ y ∈ items, Same x y

/-- Table values outside the comparison domain are never consulted.
NaN there makes them ineligible as a consistent comparison result. -/
def table : Table
  | .number x,.number y => sign (rank x) (rank y)
  | .bigint x,.bigint y => sign x y
  | _,_ => .nan

private theorem pairs {x y : Value} (pair : Same x y) :
    ∃ i j, table x x = sign i i ∧ table x y = sign i j ∧ table y x = sign j i := by
  rcases pair with ⟨a,b,rfl,rfl⟩|⟨a,b,rfl,rfl⟩ <;> exact ⟨_,_,rfl,rfl,rfl⟩

private theorem triples {x y z : Value} (xy : Same x y) (yz : Same y z) :
    ∃ i j k, table x y = sign i j ∧ table y z = sign j k ∧ table x z = sign i k := by
  rcases xy with ⟨a,b,rfl,rfl⟩|⟨a,b,rfl,rfl⟩ <;>
    rcases yz with ⟨c,d,eq,rfl⟩|⟨c,d,eq,rfl⟩ <;>
    cases eq <;> exact ⟨_,_,_,rfl,rfl,rfl⟩

variable {δ : Dispatch} {o : ObjectId} {r : Realm} {start : Heap}
  {items : List Value} {x y : Value}

theorem laws (valid : Uniform items) : Laws items table := by
  constructor
  · intro x hx y hy
    obtain ⟨i,j,_,eq,_⟩ := pairs (valid x hx y hy)
    rw [eq,sign]; split <;> try split
    all_goals intro bad; cases bad
  · intro x hx
    obtain ⟨i,j,eq,_,_⟩ := pairs (valid x hx x hx)
    rw [eq,sign_zero]
  · intro x hx y hy
    obtain ⟨i,j,_,xy,yx⟩ := pairs (valid x hx y hy)
    rw [xy,yx,sign_zero,sign_zero]
    exact Eq.symm
  all_goals
    intro x hx y hy z hz
    obtain ⟨i,j,k,xy,yz,xz⟩ := triples (valid x hx y hy) (valid y hy z hz)
    simp only [xy,yz,xz,sign_zero,sign_neg,sign_pos]
    omega

theorem default_program (r : Realm) (pair : Same x y) :
    TypedFn.compareObserved r .undefined x y = .done ⟨table x y,none⟩ := by
  rcases pair with ⟨a,b,rfl,rfl⟩|⟨a,b,rfl,rfl⟩
  · unfold TypedFn.compareObserved TypedFn.compareTypedArrayElements
    simp only [ne_eq,not_true_eq_false,ite_false,numeric]
    rfl
  · simp only [TypedFn.compareObserved,TypedFn.compareTypedArrayElements,table,sign,
      ne_eq,not_true_eq_false,ite_false]
    split <;> try split
    all_goals rfl

/-- Exact default-sort consistency, including all hypothetical pairs,
no writes to the receiver or its prototype chain, and totality. -/
theorem consistent (valid : Uniform items) :
    Consistent δ o (TypedFn.compareObserved r .undefined) items start table := by
  refine ⟨⟨laws valid,?_,?_⟩,?_⟩
  · intro h _ x hx y hy z out run
    rw [default_program r (valid x hx y hy)] at run
    cases run
    exact ⟨_,rfl,rfl⟩
  · intro h _ x hx y hy target _ z out mod
    rw [default_program r (valid x hx y hy)] at mod
    cases mod
  · intro h _ x hx y hy
    rw [default_program r (valid x hx y hy)]
    exact ⟨_,_,.done⟩

end Ecma262.Runtime.TypedSorting
