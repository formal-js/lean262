module

public import Ecma262.Runtime.ArrayMoves.Effects

@[expose] public section

namespace Ecma262.Runtime.ArrayMoves
open ReferenceRecords OperatorsAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def clamp (len : Nat) : Extended → Nat
  | .inf true => 0
  | .inf false => len
  | .finite z => if z < 0 then (len + z).toNat else min z.toNat len

def clamped (δ : Dispatch) (r : Realm) (x : Value) (len : Nat) : Effect Nat :=
  followed (coercion δ (toIntegerOrInfinity r.options x)) fun i => success (clamp len i)

def finishAt (δ : Dispatch) (r : Realm) (stop : Value) (len : Nat) : Effect Nat :=
  if stop = .undefined then success len else clamped δ r stop len

variable {r : Realm} {δ : Dispatch} {x : Value} {h z : Heap}
  {len last src dst i j count : Nat}

theorem run_clamped : run δ (ArrayFn.clamped r x len) = clamped δ r x len := by
  simp only [ArrayFn.clamped,clamped,run_coercion,toClampedIndex,toAbsoluteIndex,
    Bind.bind,coercion_bind,pure,followed_assoc]
  congr 1
  funext a
  cases a with
  | inf neg => cases neg <;> exact followed_success _ _
  | finite z =>
    simp only [coercion,followed_success,clamp,Extended.clamp]
    split
    · rw [Nat.min_eq_right (by omega)]
    · rw [Nat.min_comm]

theorem run_finish : run δ (ArrayFn.finalIndex r x len) = finishAt δ r x len := by
  unfold ArrayFn.finalIndex finishAt
  split
  · exact run_done _
  · exact run_clamped

theorem clamped_le (pass : clamped δ r x len h z (.ok i)) : i ≤ len := by
  obtain ⟨_,a,_,_,eq⟩ := followed_ok.mp pass
  have := Except.ok.inj eq
  cases a with
  | inf neg => cases neg <;> simp [clamp] at this <;> omega
  | finite z => simp only [clamp] at this; split at this <;> omega

theorem finish_le (pass : finishAt δ r x len h z (.ok i)) : i ≤ len := by
  unfold finishAt at pass
  split at pass
  · exact Nat.le_of_eq (Except.ok.inj pass.2)
  · exact clamped_le pass

/-- The mathematical count can be negative. Truncation changes neither
the direction test nor the number of positive-count iterations. -/
def span (len src dst last : Nat) := min ((last : Int) - src) ((len : Int) - dst)

def backward (src dst count : Nat) : Bool := decide (src < dst ∧ dst < src + count)

theorem span_nat (len src dst last : Nat) :
    (span len src dst last).toNat = min (last - src) (len - dst) := by
  unfold span
  omega

theorem span_backward :
    backward src dst (span len src dst last).toNat = true ↔
      (src : Int) < dst ∧ (dst : Int) < src + span len src dst last := by
  simp only [backward,decide_eq_true_eq]
  omega

theorem active : i < (span len src dst last).toNat ↔
    (0 : Int) < span len src dst last - i := by omega

def offset (src dst count i : Nat) :=
  if backward src dst count then count - i - 1 else i

def direction (src dst count : Nat) : Int := if backward src dst count then -1 else 1

theorem start_offset (more : 0 < count) (base : Nat) :
    (base + offset src dst count 0 : Nat) =
      (if backward src dst count then (base : Int) + count - 1 else base) := by
  unfold offset
  split <;> omega

theorem next_offset (more : i + 1 < count) (base : Nat) :
    (base + offset src dst count (i+1) : Nat) =
      (base : Int) + offset src dst count i + direction src dst count := by
  unfold offset direction
  split <;> omega

theorem offset_range (more : i < count) :
    offset src dst count i < count ∧ offset src dst count (offset src dst count i) = i := by
  unfold offset
  split <;> omega

theorem offset_injective (a : i < count) (b : j < count)
    (eq : offset src dst count i = offset src dst count j) : i = j := by
  rw [← (offset_range (src := src) (dst := dst) a).2,eq,(offset_range b).2]

theorem offset_bounds (upper : last ≤ len) (more : i < (span len src dst last).toNat) :
    let k := offset src dst (span len src dst last).toNat i
    src + k < last ∧ src + k < len ∧ dst + k < len := by
  have := (offset_range (src := src) (dst := dst) more).1
  unfold span at *
  dsimp
  omega

/-- A completed write can never target the source of a later iteration.
This is only a statement about positions. Proxy effects on other properties
are intentionally unrestricted. -/
theorem no_overwrite (before : i < j) (active : j < count) :
    dst + offset src dst count i ≠ src + offset src dst count j := by
  simp only [offset,backward,decide_eq_true_eq]
  split <;> omega

theorem reverse_bounds (more : i < len / 2) :
    i < len - i - 1 ∧ len - i - 1 < len ∧ len / 2 ≤ len - i - 1 := by omega

theorem reverse_distinct (before : i < j) (more : j < len / 2) :
    i < j ∧ j < len - j - 1 ∧ len - j - 1 < len - i - 1 := by omega

theorem reverse_coverage (inside : j < len) :
    (∃ i < len/2, j = i ∨ j = len - i - 1) ↔ 2*j+1 ≠ len := by
  constructor
  · rintro ⟨i,more,eq⟩; omega
  · intro ne
    by_cases lo : j < len/2
    · exact ⟨j,lo,.inl rfl⟩
    · exact ⟨len-j-1,by omega,.inr (by omega)⟩

theorem reversed_range (inside : i < len) :
    len - i - 1 < len ∧ len - (len - i - 1) - 1 = i := by omega

end Ecma262.Runtime.ArrayMoves
