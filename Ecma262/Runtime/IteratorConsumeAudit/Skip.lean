module

public import Ecma262.Runtime.IteratorVisitAudit.Counter
public import Ecma262.Runtime.IteratorEager

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.IteratorConsumeAudit
open Number IteratorVisitAudit
set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

/-- None means positive infinity. The finite case uses the mathematical
value of a Number, including either sign of zero. No ToNumber occurs. -/
def Limit : Number → Option Nat → Prop
  | .inf false,none => True
  | .finite sign m,some n => signed sign (ticks m) = (↑(n * scale) : Int) ∧ n < 2^53
  | _,_ => False

theorem finite_skip (sign : Bool) (m : Magnitude) :
    IteratorFn.skipCount (.number (.finite sign m)) =
      if ticks m % scale ≠ 0 then .error .typeError
      else if signed sign (ticks m / scale) < 0 ∨ signed sign (ticks m / scale) ≥ 2^53
        then .error .rangeError else .ok (.finite sign m) := by
  simp only [IteratorFn.skipCount,Number.isIntegral,Bool.not_eq_true',beq_eq_false_iff_ne,
    Number.intForBits]
  rfl

private theorem scaled (sign : Bool) (t d : Nat) (multiple : t % d = 0)
    (nonnegative : 0 ≤ signed sign (t / d)) :
    signed sign t = (↑((signed sign (t / d)).toNat * d) : Int) := by
  rw [Int.natCast_mul,Int.toNat_of_nonneg nonnegative]
  have prod := congrArg Int.ofNat (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero multiple))
  change (↑(t / d * d) : Int) = ↑t at prod
  rw [Int.natCast_mul] at prod
  cases sign <;> simp only [signed,ite_true,Bool.false_eq_true,ite_false,Int.neg_mul,prod]

def boundOf : Number → Option Nat
  | .inf false => none
  | x => some x.intForBits.toNat

theorem validated {v : Value} {limit : Number} (ok : IteratorFn.skipCount v = .ok limit) :
    Limit limit (boundOf limit) := by
  cases v <;> first | contradiction | skip
  case undefined => cases ok; exact ⟨rfl,by decide⟩
  rename_i x
  cases x with
  | nan => contradiction
  | inf sign => cases sign <;> cases ok; exact True.intro
  | finite sign m =>
    rw [finite_skip] at ok
    split at ok
    · contradiction
    next exactM =>
      split at ok
      · contradiction
      next inside =>
        cases ok
        have ne : ticks m % scale = 0 := Classical.byContradiction exactM
        change Limit _ (some (signed sign (ticks m / scale)).toNat)
        refine ⟨scaled _ _ _ ne ?_,?_⟩
        · exact Int.not_lt.mp (fun lt => inside (.inl lt))
        · generalize signed sign (ticks m / scale) = q at *
          omega

private theorem magnitude {sign : Bool} {t n d : Nat}
    (eq : signed sign t = (↑(n * d) : Int)) (pos : 0 < d) :
    t % d = 0 ∧ signed sign (t / d) = n := by
  have size : t = n * d := by
    cases sign
    · exact Int.ofNat_inj.mp eq
    · simp only [signed,ite_true] at eq
      generalize n*d = k at *
      omega
  subst t
  rw [Nat.mul_mod_left,Nat.mul_div_cancel _ pos]
  refine ⟨rfl,?_⟩
  cases sign
  · rfl
  · have zero : n * d = 0 := by
      simp only [signed,ite_true] at eq
      generalize n*d = k at *
      omega
    rw [show n = 0 from (Nat.mul_eq_zero.mp zero).resolve_right (Nat.ne_of_gt pos)]
    rfl

/-- The permitted Number arguments are exactly positive infinity and
the integers from zero through 2^53−1. In the latter case the bound
computed from the representation equals the mathematical integer. -/
theorem accepted {limit : Number} {bound : Option Nat} :
    IteratorFn.skipCount (.number limit) = .ok limit ∧ boundOf limit = bound ↔ Limit limit bound := by
  constructor
  · rintro ⟨ok,rfl⟩; exact validated ok
  · intro good
    cases limit with
    | nan => cases bound <;> contradiction
    | inf sign => cases sign <;> cases bound <;> first | contradiction | exact ⟨rfl,rfl⟩
    | finite sign m =>
      cases bound with
      | none => contradiction
      | some n =>
        obtain ⟨eq,small⟩ := good
        obtain ⟨integral,num⟩ := magnitude eq (by decide)
        rw [finite_skip,ite_eq_right (by simp only [integral,ne_eq,not_true_eq_false,not_false_eq_true]),
          num,ite_eq_right (by omega)]
        exact ⟨rfl,congrArg some (congrArg Int.toNat num)⟩

def waiting : Option Nat → Nat → Bool
  | none,_ => true
  | some n,i => decide (i < n)

def count : Option Nat → Nat → Number
  | none,i => counter i
  | some n,i => counter (min i n)

theorem start_count (bound : Option Nat) : count bound 0 = .zero := by
  cases bound <;> simp only [count,Nat.zero_min,counter_zero]

private theorem compare_counts (i n d : Nat) (pos : 0 < d) :
    (some (decide ((↑(min i n * d) : Int) < ↑(n * d))) == some true) = decide (i < n) := by
  have lt : min i n * d < n * d ↔ i < n := by
    rw [Nat.mul_lt_mul_right pos]
    omega
  apply Bool.eq_iff_iff.mpr
  simp
  simpa only [Int.natCast_mul] using (Int.ofNat_lt.trans lt)

/-- A bounded skip is exact until its threshold and stays at that
threshold thereafter. With infinity the Number counter eventually
stops changing, but the skip test stays true forever. -/
theorem threshold {limit : Number} {bound : Option Nat} (valid : Limit limit bound) (i : Nat) :
    ((count bound i).lessThan limit == some true) = waiting bound i ∧
    (if waiting bound i then (count bound i).add .one else count bound i) = count bound (i+1) := by
  cases bound with
  | none =>
    cases limit <;> first | contradiction | skip
    rename_i sign
    cases sign <;> first | contradiction | skip
    obtain ⟨_,eq,_⟩ := counter_exact i
    simp only [count,waiting,ite_true]
    exact ⟨by rw [eq];rfl,counter_succ i⟩
  | some n =>
    cases limit <;> first | contradiction | skip
    case inf sign => cases sign <;> contradiction
    rename_i sign m
    obtain ⟨value,small⟩ := valid
    constructor
    · obtain ⟨_,eq,t⟩ := counter_exact (min i n)
      have bound : min i n ≤ 2^53 := Nat.le_trans (Nat.min_le_right i n) (Nat.le_of_lt small)
      rw [count,eq,lessThan,t,Nat.min_eq_left bound,value,waiting]
      change (some (decide ((↑(min i n * scale) : Int) < ↑(n * scale))) == some true) = _
      exact compare_counts i n scale (by decide)
    · simp only [count,waiting,decide_eq_true_eq]
      split
      · rw [counter_succ,show min i n + 1 = min (i+1) n by omega]
      · rw [show min i n = min (i+1) n by omega]

end Ecma262.Runtime.IteratorConsumeAudit
