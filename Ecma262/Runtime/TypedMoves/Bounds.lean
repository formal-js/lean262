module

public import Ecma262.Runtime.TypedMoves.Steps

@[expose] public section

namespace Ecma262.Runtime.TypedMoves
open ArrayMoves
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def retained (count len src dst : Nat) :=
  min (count : Int) (min ((len : Int) - src) ((len : Int) - dst))

def bytes (view : TypedArraySlots) (count len src dst : Nat) :=
  (retained count len src dst).toNat * view.element.size

variable {view : TypedArraySlots} {w : TypedWitness} {src dst count len capacity i j : Nat}

theorem retained_nat :
    (retained count len src dst).toNat = min count (min (len - src) (len - dst)) := by
  unfold retained
  omega

/-- The new length may have increased, decreased or even fallen below
one of the starts. This is the largest possible still-applicable prefix. -/
theorem retained_maximal :
    i < (retained count len src dst).toNat ↔
      i < count ∧ src + i < len ∧ dst + i < len := by
  rw [retained_nat]
  omega

theorem fill_maximal :
    i < min dst len - src ↔ src + i < dst ∧ src + i < len := by omega

theorem width (e : Buffer.Element) : 0 < e.size := Buffer.Element.size_pos e

theorem limits (valid : w.outOfBounds = false) :
    ∃ cap, w.cached = some cap ∧ typedPosition w.view w.length ≤ cap := by
  obtain ⟨obj,v,(_|cap)⟩ := w
  · contradiction
  refine ⟨cap,rfl,?_⟩
  simp only [TypedWitness.outOfBounds,Bool.or_eq_false_iff,decide_eq_false_iff_not,
    Nat.not_lt] at valid
  simp only [typedPosition,TypedWitness.length,Option.getD_some]
  cases a : v.arrayLength with
  | some n =>
    rw [a] at valid
    rw [Nat.add_comm]; exact valid.2
  | none =>
    have := Nat.div_mul_le_self (cap - v.byteOffset) v.element.size
    dsimp only
    omega

theorem signed_count (view : TypedArraySlots) :
    ((retained count len src dst) * view.element.size).toNat =
      bytes view count len src dst := by
  unfold bytes
  generalize retained count len src dst = z
  by_cases pos : 0 ≤ z
  · rw [Int.toNat_mul pos (by omega),Int.toNat_natCast]
  · rw [Int.toNat_eq_zero.mpr (by omega : z ≤ 0),Nat.zero_mul,Int.toNat_eq_zero]
    exact Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)

theorem active :
    i < bytes view count len src dst ↔
      (0 : Int) < retained count len src dst * view.element.size - i := by
  rw [← signed_count]
  omega

theorem backward_iff (view : TypedArraySlots) :
    backward (typedPosition view src) (typedPosition view dst) (bytes view count len src dst) = true ↔
      (typedPosition view src : Int) < typedPosition view dst ∧
      (typedPosition view dst : Int) < typedPosition view src +
        retained count len src dst * view.element.size := by
  simp only [backward,decide_eq_true_eq,← signed_count]
  omega

theorem bytes_fit (more : i < bytes view count len src dst) :
    typedPosition view src + i < typedPosition view len ∧
    typedPosition view dst + i < typedPosition view len := by
  unfold bytes at more
  have nonzero : 0 < (retained count len src dst).toNat := by
    apply Nat.pos_of_ne_zero
    intro empty
    rw [empty,Nat.zero_mul] at more
    omega
  have sub := (retained_maximal (count := count) (len := len) (src := src) (dst := dst)
    (i := (retained count len src dst).toNat - 1)).mp (by omega)
  have bound (k : Nat) (le : k + (retained count len src dst).toNat ≤ len) :
      typedPosition view k + i < typedPosition view len := by
    have room := Nat.mul_le_mul_right view.element.size le
    rw [Nat.add_mul] at room
    unfold typedPosition
    omega
  exact ⟨bound src (by omega),bound dst (by omega)⟩

theorem positions (valid : w.outOfBounds = false)
    (cache : w.cached = some capacity)
    (more : i < bytes w.view count w.length src dst) :
    let first := typedPosition w.view src
    let dest := typedPosition w.view dst
    let n := bytes w.view count w.length src dst
    first + offset first dest n i < capacity ∧ dest + offset first dest n i < capacity := by
  obtain ⟨_,stored,total⟩ := limits valid
  rw [cache] at stored
  cases stored
  have bounds := bytes_fit ((offset_range (src := typedPosition w.view src)
    (dst := typedPosition w.view dst) more).1)
  exact ⟨Nat.lt_of_lt_of_le bounds.1 total,Nat.lt_of_lt_of_le bounds.2 total⟩

end Ecma262.Runtime.TypedMoves
