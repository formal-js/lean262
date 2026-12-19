module

public import Ecma262.Runtime.ObjectGrouping.Base
public import Ecma262.Runtime.ForOfAudit.Head
public import Ecma262.Runtime.IteratorLazy

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.IteratorWindowAudit
open ReferenceRecords OperatorsAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2200

/-- Remaining values for take and drop, with no sentinel finite counter. -/
inductive Count where
  | finite (n : Nat)
  | forever
  deriving DecidableEq

namespace Count

def safe : Count → Prop
  | .finite n => n < 2^53
  | .forever => True

def number : Count → Number
  | .finite n => .ofInt n
  | .forever => .inf false

def pred : Count → Count
  | .finite n => .finite (n-1)
  | .forever => .forever

theorem pred_safe {c : Count} (valid : c.safe) : c.pred.safe := by
  cases c <;> simp only [safe,pred] at * <;> first | trivial | omega

/-- Subtracting 1 in binary64 is exact at every positive finite counter
reachable from the public method, including cancellation at 1. -/
theorem subtract (n : Nat) (small : n+1 < 2^53) :
    (number (.finite (n+1))).subtract .one = number (.finite n) := by
  obtain ⟨m,eq,ticks⟩ := Index.at_ofInt _ small
  have one : Number.ticks (⟨1023 * 2^52, by decide⟩ : Magnitude) = Number.scale :=
    by decide +kernel
  have sub : (↑(Number.ticks m) : Int) + -(Number.scale : Int) = Int.ofNat (n*Number.scale) := by
    rw [ticks,Nat.succ_mul,Int.natCast_add,Int.add_neg_cancel_right]
    rfl
  rw [number,eq,number,Number.subtract,Number.one,Number.unaryMinus,Number.add]
  change Number.roundTicks (decide ((↑(Number.ticks m) : Int) +
      -(Number.ticks ⟨1023 * 2^52,by decide⟩ : Int) < 0) || false)
      ((↑(Number.ticks m) : Int) + -(Number.ticks ⟨1023 * 2^52,by decide⟩ : Int)).natAbs 1 _ = _
  rw [one,sub,Bool.or_false,Number.ofInt]
  have nonneg (v : Nat) : decide ((v : Int) < 0) = false := by
    exact decide_eq_false (Int.not_lt.mpr (Int.natCast_nonneg v))
  rw [Int.ofNat_eq_natCast,nonneg,nonneg,Int.natAbs_natCast,Int.natAbs_natCast]

theorem dec {c : Count} (valid : c.safe) (nonzero : c ≠ .finite 0) :
    c.number.subtract .one = c.pred.number := by
  match c with
  | .forever => rfl
  | .finite 0 => contradiction
  | .finite (n+1) => exact subtract _ valid

private theorem times {n m : Nat} (pos : 0 < m) : 0 < n*m ↔ ¬n=0 :=
  ⟨fun h e => by rw [e,Nat.zero_mul] at h; contradiction,
   fun ne => Nat.mul_pos (Nat.pos_of_ne_zero ne) pos⟩

theorem positive {c : Count} (valid : c.safe) :
    (Number.zero.lessThan c.number == some true) = true ↔ c ≠ .finite 0 := by
  match c with
  | .forever => simp [number,Number.zero,Number.lessThan]
  | .finite n =>
    obtain ⟨m,eq,ticks⟩ := Index.at_ofInt n valid
    have pos : 0 < Number.scale := by decide
    have zero : Number.ticks 0 = 0 := by decide +kernel
    rw [number,eq,Number.zero,Number.lessThan]
    change ((some (decide ((Number.ticks 0 : Int) < ↑(Number.ticks m))) == some true) = true ↔ _)
    rw [zero,ticks,beq_iff_eq,Option.some.injEq,decide_eq_true_eq,Int.ofNat_lt,
      Ne,Count.finite.injEq]
    exact times pos

theorem zero {c : Count} (valid : c.safe) :
    c.number = Number.zero ↔ c = .finite 0 := by
  cases c with
  | forever => simp [number,Number.zero]
  | finite n =>
    cases n with
    | zero => exact iff_of_true (by decide +kernel) rfl
    | succ n =>
      have pos := (positive valid).mpr (by simp)
      constructor
      · intro eq
        rw [eq] at pos
        exact False.elim ((by decide +kernel :
          (Number.zero.lessThan Number.zero == some true) ≠ true) pos)
      · intro eq; cases eq

end Count

end Ecma262.Runtime.IteratorWindowAudit
