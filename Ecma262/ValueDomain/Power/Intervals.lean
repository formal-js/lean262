module

public import Ecma262.ValueDomain.Power.Constants
public import Ecma262.ValueDomain.Sqrt.Exact

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.ValueDomain.Angles
open Real Ecma262.Runtime Number.Rounding
open scoped Real.Algebra
set_option exponentiation.threshold 2200

theorem classifier_neg (x : Real) : (-x).classifier = -x.classifier := by
  have bound (i : Int) : boundary (-i) = -boundary i := by
    apply cancel (y := ofInt (2*(Number.scale:Int))) (ofInt_nonzero (by decide +kernel))
    rw [neg_mul,boundary_scale,boundary_scale,ofInt_neg]
  have a (i : Int) : classifier (-x) < 2*(-i) ↔ 2*i < classifier x := by
    rw [classifier_lt,classifier_gt,bound,neg_lt]
  have b (i : Int) : 2*(-i) < classifier (-x) ↔ classifier x < 2*i := by
    rw [classifier_gt,classifier_lt,bound,neg_lt]
  have := a (classifier x / 2)
  have := b (classifier x / 2)
  have := b (classifier x / 2 + 1)
  omega

/-- Unlike real zero, a nonzero real retains its sign upon underflow. -/
theorem negative_rounding {x : Real} (pos : 0 < x) :
    (-x).toNumber = x.toNumber.unaryMinus := by
  have h := (classifier_gt x 0).mpr pos
  rw [Real.toNumber,Real.toNumber,classifier_neg,Int.natAbs_neg,
    show decide (-classifier x < 0) = true from decide_eq_true (by omega),
    show decide (classifier x < 0) = false from decide_eq_false (by omega)]
  unfold Number.roundTicks
  dsimp only
  split <;> rfl

abbrev piRank : Magnitude := 0x400921fb54442d18
abbrev halfRank : Magnitude := 0x3ff921fb54442d18

theorem half_pi : Circle.quarterLength =
    divide pi 2 (ofInt_nonzero (by decide : (2:Int) ≠ 0)) := by
  apply cancel (y := 2) (ofInt_nonzero (by decide : (2:Int) ≠ 0))
  rw [divide_mul,mul_comm]; rfl

theorem rounded_half : Circle.quarterLength.toNumber = .finite false halfRank := by
  have eq : Circle.quarterLength * ofInt (2 * 10^18:Nat) = pi * ofInt (10^18:Nat) := by
    rw [Int.natCast_mul,← Real.ofInt_product,← mul_assoc,mul_comm Circle.quarterLength]; rfl
  exact LogConstants.between (a := 3141592653589793237) (b := 3141592653589793240)
    (d := 2 * 10^18) (e := 2 * 10^18) halfRank (by decide) (by decide) (by decide)
    (by rw [eq];exact pi_bounds.1) (by rw [eq];exact pi_bounds.2)
    (by decide +kernel) (by decide +kernel)

theorem runtime_half : (Math.constant .pi).divide (Number.ofInt 2) =
    Circle.quarterLength.toNumber := by rw [rounded_half];decide +kernel

theorem pi_straddled :
    ofTicks (grid piRank.val) < pi ∧ pi < ofTicks (grid (piRank.val + 1)) := by
  have pos : 0 < ofInt (10^18:Nat) := (ofInt_lt 0 _).mpr (by decide)
  constructor
  · rw [← mul_lt_iff pos]
    refine lt_of_lt_of_le ?_ pi_bounds.1
    rw [ofTicks,boundary_mul,ofInt,ofTicks,boundary_order]
    decide +kernel
  rw [← mul_lt_iff pos]
  refine lt_of_le_of_lt pi_bounds.2 ?_
  rw [ofTicks,boundary_mul,ofInt,ofTicks,boundary_order]
  decide +kernel

theorem rounded_neg : (-pi).toNumber = .finite true piRank ∧
    (-Circle.quarterLength).toNumber = .finite true halfRank := by
  rw [negative_rounding Ecma262.ValueDomain.Real.pi_positive,negative_rounding Ecma262.ValueDomain.Real.Circle.quarterLength_pos,
    ← pi_constant,rounded_half]
  exact ⟨rfl,rfl⟩

theorem tick_rank (m k : Magnitude) : Number.ticks m < Number.ticks k ↔ m.val < k.val := by
  change grid m.val < grid k.val ↔ _
  exact ⟨fun h => Nat.lt_of_not_ge fun rev => Nat.not_lt_of_ge (grid_mono rev) h, grid_strict⟩

theorem real_bound (m : Magnitude) : ofTicks (Number.ticks m) ≤ pi ↔ m.val ≤ piRank.val := by
  constructor
  · intro le
    apply Classical.byContradiction
    intro rev
    have h := grid_mono (show piRank.val+1 ≤ m.val by omega)
    have lt := lt_of_le_of_lt le pi_straddled.2
    rw [ofTicks,ofTicks,boundary_order] at lt
    change (2:Int)*↑(grid m.val) < 2*↑(grid (piRank.val+1)) at lt
    omega
  intro le
  apply le_trans _ (.inl pi_straddled.1)
  have h := grid_mono le
  change boundary (2*↑(grid m.val)) ≤ boundary (2*↑(grid piRank.val))
  rw [boundary_le]; change (2:Int)*↑(grid m.val) ≤ 2*↑(grid piRank.val)
  omega

private theorem ticks_zero (m : Magnitude) : Number.ticks m = 0 ↔ m = 0 :=
  ⟨fun h => Number.ticks_injective (h.trans (by rfl)),by rintro rfl; rfl⟩

private theorem symmInterval (k : Magnitude) (p : k ≠ 0) (x : Number) :
    (Number.finite false k).lessThan (Math.absValue x) = some false ↔
      Interval.number.contains (.finite true k) .inclusive (.finite false k) .inclusive x := by
  have pk := Number.ticks_positive k p
  cases x with
  | nan => simp [Interval.Order.contains,Interval.number,Number.lessThan,Math.absValue]
  | inf b => cases b <;> simp [Interval.Order.contains,Interval.number,Interval.Order.bound,
      Interval.numberLT,Number.lessThan,Math.absValue,Number.zero,Number.negZero]
  | finite s m =>
    have eq : m = k ↔ Number.ticks m = Number.ticks k := ⟨congrArg _,Number.ticks_injective⟩
    cases s <;> simp [Interval.Order.contains,Interval.number,Interval.Order.bound,
      Interval.numberLT,Number.lessThan,Math.absValue,Number.zero,Number.negZero,Number.signed,
      p,eq,eq_comm (a:=k) (b:=m)] <;> omega

theorem acos_allowed (arg x : Number) : (MathInput.unary .acos arg).allowed x ↔
    Interval.number.contains .zero .inclusive pi.toNumber .inclusive x := by
  rw [← pi_constant]
  change Math.negative x = false ∧ (Number.finite false piRank).lessThan x = some false ↔
    Interval.number.contains .zero .inclusive (.finite false piRank) .inclusive x
  have p : piRank ≠ 0 := by decide
  have pk := Number.ticks_positive piRank p
  cases x with
  | nan => simp [Interval.Order.contains,Interval.number,Number.lessThan]
  | inf b => cases b <;> simp [Interval.Order.contains,Interval.number,Interval.Order.bound,
      Interval.numberLT,Number.lessThan,Math.negative,Number.zero,Number.negZero]
  | finite s m =>
    have eq : m = piRank ↔ Number.ticks m = Number.ticks piRank :=
      ⟨congrArg _,Number.ticks_injective⟩
    have hz := (ticks_zero m).symm
    have ht : Number.ticks 0 = 0 := by decide
    cases s <;> simp [Interval.Order.contains,Interval.number,Interval.Order.bound,
      Interval.numberLT,Number.lessThan,Math.negative,Number.zero,Number.negZero,Number.signed,
      p,eq,hz,eq_comm (a:=(0:Magnitude)) (b:=m)] <;> omega

theorem asin_allowed (arg x : Number) : (MathInput.unary .asin arg).allowed x ↔
    Interval.number.contains (-Circle.quarterLength).toNumber .inclusive
      Circle.quarterLength.toNumber .inclusive x := by
  rw [rounded_neg.2,rounded_half]
  change ((Math.constant .pi).divide (Number.ofInt 2)).lessThan _ = some false ↔ _
  rw [runtime_half,rounded_half]
  exact symmInterval halfRank (by decide) x

theorem atan_allowed (arg x : Number) : (MathInput.unary .atan arg).allowed x ↔
    Interval.number.contains (-Circle.quarterLength).toNumber .inclusive
      Circle.quarterLength.toNumber .inclusive x := asin_allowed arg x

theorem absolute (v : Real) : v.abs ≤ pi ↔ -pi ≤ v ∧ v ≤ pi := by
  have neg : -pi ≤ 0 := by
    rw [← neg_zero,neg_le]
    exact .inl Ecma262.ValueDomain.Real.pi_positive
  rcases trichotomy v 0 with lt|eq|gt
  · rw [abs_negative lt,← neg_le pi (-v),neg_neg]
    exact ⟨fun a => ⟨a,.inl (lt_trans lt Ecma262.ValueDomain.Real.pi_positive)⟩,And.left⟩
  have nn : 0 ≤ v := .inr eq.symm
  rw [abs_nonnegative nn]
  exact ⟨fun a => ⟨le_trans neg nn,a⟩,And.right⟩
  rw [abs_nonnegative (.inl gt)]
  exact ⟨fun a => ⟨le_trans neg (.inl gt),a⟩,And.right⟩

/-- atan2 uses the mathematical endpoints ±π. The two neighboring
Number values on either side of π give the exact comparison. -/
theorem atan2_allowed (y x n : Number) : (MathInput.atan2 y x).allowed n ↔
    ∃ v, mathematical (.number n) = some v ∧ -pi ≤ v ∧ v ≤ pi := by
  change (Number.finite false piRank).lessThan (Math.absValue n) = some false ↔ _
  cases n with
  | nan => simp [Number.lessThan,Math.absValue,mathematical]
  | inf b => simp [Number.lessThan,Math.absValue,mathematical]
  | finite s m =>
    have a : (finite s m).abs = ofTicks (Number.ticks m) :=
      Option.some.inj (MathAudit.abs_finite s m).symm
    simp only [finite_value,Option.some.injEq,exists_eq_left',
      ← absolute,a,real_bound,Math.absValue,Number.lessThan,Number.signed,ite_false,
      Bool.false_eq_true,Option.some.injEq,decide_eq_false_iff_not]
    rw [Int.ofNat_lt,tick_rank];omega


def Within (args : MathInput) (n : Number) : Prop :=
  match args with
  | .unary .acos _ => Interval.number.contains .zero .inclusive pi.toNumber .inclusive n
  | .unary .asin _ | .unary .atan _ =>
    Interval.number.contains (-Circle.quarterLength).toNumber .inclusive
      Circle.quarterLength.toNumber .inclusive n
  | .atan2 _ _ => ∃ v, mathematical (.number n) = some v ∧ -pi ≤ v ∧ v ≤ pi
  | _ => True

theorem allowed (args : MathInput) (n : Number) : args.allowed n ↔ Within args n := by
  cases args with
  | unary op arg =>
    cases op with
    | acos => exact acos_allowed arg n
    | asin => exact asin_allowed arg n
    | atan => exact atan_allowed arg n
    | _ => rfl
  | atan2 y x => exact atan2_allowed y x n
  | hypot => rfl

theorem delegated (policy : MathPolicy) (args : MathInput)
    (run : args.decision = .external req) : Within args (policy.resolve args) :=
  (allowed ..).mp (policy.resolve_allowed args run)


private theorem exact_atan2 (y x n : Number) (run : Math.decideAtan2 y x = .exact n)
    (ok : n ≠ .nan) : (MathInput.atan2 y x).allowed n := by
  have hz (s : Bool) : (MathInput.atan2 y x).allowed (.finite s 0) := by cases s <;> rfl
  cases y <;> cases x <;> simp [Math.decideAtan2] at run
  all_goals
    repeat' split at run
    all_goals first | contradiction | (cases run; first | contradiction | apply hz) |
      (subst n; first | contradiction | apply hz)

private theorem exact_unary (op : Math.Unary) (x n : Number)
    (run : Math.decideUnary op x = .exact n) (ok : n ≠ .nan) :
    (MathInput.unary op x).allowed n := by
  have zero {s : Bool} {m : Magnitude} (z : (Number.finite s m).isZero = true) : m = 0 := by
    simpa [Number.isZero] using z
  cases op with
  | acos | asin | atan =>
    cases x <;> simp [Math.decideUnary,Number.isNaN] at run
    all_goals
      repeat' split at run
      all_goals cases run
      all_goals first | exact False.elim (ok rfl) | exact ⟨rfl,rfl⟩ | skip
      all_goals
        rename_i z
        first | cases z | (rw [zero z]; simp only [MathInput.allowed,runtime_half,rounded_half];rfl)
  | _ => trivial

/-- All returned non-NaN angles, including directly computed signed
zeros, satisfy the prescribed intervals. -/
theorem returned (policy : MathPolicy) (args : MathInput)
    (ok : policy.resolve args ≠ .nan) : Within args (policy.resolve args) := by
  cases run : args.decision with
  | external => exact delegated policy args run
  | exact n =>
    rw [policy.resolve_exact args run] at ok ⊢
    apply (allowed ..).mp
    cases args with
    | unary op x => exact exact_unary op x n run ok
    | atan2 y x => exact exact_atan2 y x n run ok
    | hypot => trivial

end Ecma262.ValueDomain.Angles
