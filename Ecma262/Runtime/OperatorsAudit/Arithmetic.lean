module

public import Ecma262.Runtime.OperatorsAudit.Coercion
public import Ecma262.Runtime.OperatorsAudit.Shift
public import Ecma262.ArithmeticProof
public import Ecma262.ExponentiationProof

@[expose] public section

namespace Ecma262.Runtime.OperatorsAudit
open ReferenceRecords

set_option maxRecDepth 512
set_option maxHeartbeats 160000

/-- Use the independently checked arithmetic relations, the numbered
exponentiation steps, and the signed or unsigned 32-bit result word. -/
def NumberResult (r : Realm) (x : Number) (op : BinaryOp) (y z : Number) : Prop :=
  match op with
  | .pow => z = Number.Power.result r.power x y
  | .mul => Number.MultiplyResult x y z
  | .div => Number.DivideResult x y z
  | .rem => Number.RemainderResult x y z
  | .add => Number.AddResult x y z
  | .sub => Number.SubtractResult x y z
  | .shl => z = x.leftShift y
  | .shr => z = x.signedRightShift y
  | .ushr => z = x.unsignedRightShift y
  | .band => z = x.bitwiseAND y
  | .bxor => z = x.bitwiseXOR y
  | .bor => z = x.bitwiseOR y

theorem number_iff (r : Realm) (x : Number) (op : BinaryOp) (y z : Number) :
    NumberResult r x op y z ↔ z = Number.Power.resolve r.power (numberOp op x y) := by
  cases op
  · simp only [NumberResult,Number.Power.result,numberOp,Number.Power.all_cases]
  · exact Number.multiply_steps_iff x y z
  · exact Number.divide_iff x y z
  · exact Number.remainder_iff x y z
  · exact Number.add_iff x y z
  · exact Number.subtract_iff x y z
  · have h := (congrArg (Number.Power.resolve r.power) (numberOp.eq_7 x y)).trans
      (Number.Power.resolve.eq_1 _ _)
    exact Iff.of_eq ((NumberResult.eq_7 r x y z).trans (congrArg (Eq z) h.symm))
  · have h := (congrArg (Number.Power.resolve r.power) (numberOp.eq_8 x y)).trans
      (Number.Power.resolve.eq_1 _ _)
    exact Iff.of_eq ((NumberResult.eq_8 r x y z).trans (congrArg (Eq z) h.symm))
  · have h := (congrArg (Number.Power.resolve r.power) (numberOp.eq_9 x y)).trans
      (Number.Power.resolve.eq_1 _ _)
    exact Iff.of_eq ((NumberResult.eq_9 r x y z).trans (congrArg (Eq z) h.symm))
  · have h := (congrArg (Number.Power.resolve r.power) (numberOp.eq_10 x y)).trans
      (Number.Power.resolve.eq_1 _ _)
    exact Iff.of_eq ((NumberResult.eq_10 r x y z).trans (congrArg (Eq z) h.symm))
  · have h := (congrArg (Number.Power.resolve r.power) (numberOp.eq_11 x y)).trans
      (Number.Power.resolve.eq_1 _ _)
    exact Iff.of_eq ((NumberResult.eq_11 r x y z).trans (congrArg (Eq z) h.symm))
  · have h := (congrArg (Number.Power.resolve r.power) (numberOp.eq_12 x y)).trans
      (Number.Power.resolve.eq_1 _ _)
    exact Iff.of_eq ((NumberResult.eq_12 r x y z).trans (congrArg (Eq z) h.symm))

def bigintAnswer (x : Int) (op : BinaryOp) (y : Int) : Outcome Value :=
  match op with
  | .pow => if y < 0 then .error (.fault .rangeError) else .ok (.bigint (x ^ y.toNat))
  | .mul => .ok (.bigint (x*y))
  | .div => if y = 0 then .error (.fault .rangeError) else .ok (.bigint (x.tdiv y))
  | .rem => if y = 0 then .error (.fault .rangeError) else .ok (.bigint (x - y * x.tdiv y))
  | .add => .ok (.bigint (x+y))
  | .sub => .ok (.bigint (x-y))
  | .shl => .ok (.bigint (unboundedShift x y))
  | .shr => .ok (.bigint (unboundedShift x (-y)))
  | .ushr => .error (.fault .typeError)
  | .band => .ok (.bigint (BigInt.bitwiseAND x y))
  | .bxor => .ok (.bigint (BigInt.bitwiseXOR x y))
  | .bor => .ok (.bigint (BigInt.bitwiseOR x y))

/-- The only arithmetic exceptions with same-type numeric arguments
are the four explicitly abrupt BigInt branches of the draft. -/
theorem bigint_abrupt (x y : Int) (op : BinaryOp) (err : Abrupt) :
    bigintAnswer x op y = .error err ↔
      (op = .pow ∧ y < 0 ∧ err = .fault .rangeError) ∨
      ((op = .div ∨ op = .rem) ∧ y = 0 ∧ err = .fault .rangeError) ∨
      (op = .ushr ∧ err = .fault .typeError) := by
  cases op <;> simp [bigintAnswer,eq_comm] <;> split <;> simp_all <;> omega

def arithmetic (r : Realm) (x : Numeric) (op : BinaryOp) (y : Numeric) : Effect Value :=
  match x,y with
  | .number a,.number b => fun h final out =>
    final = h ∧ ∃ z, NumberResult r a op b z ∧ out = .ok (.number z)
  | .bigint a,.bigint b => fun h final out => final = h ∧ out = bigintAnswer a op b
  | _,_ => failure .typeError

/-- Resolve the effectful conversion algebra by the actual runtime
interpreter, including the implementation-dependent exponentiation
branch and the bounded string operation. -/
def finish (r : Realm) (action : Eval BinaryResult) : Program Value := do
  match ← interpret action with
  | .value v => return v
  | .power x y => return .number (r.power x y)
  | .concat x y => return .string (← buildString (x.val ++ y.val))

variable {δ : Dispatch} {r : Realm}

theorem finish_bind (e : Eval α) (k : α → Eval BinaryResult) :
    run δ (finish r (Eval.bind e k)) =
      followed (coercion δ e) (fun x => run δ (finish r (k x))) := by
  unfold finish
  rw [interpret_bind]
  simp only [Bind.bind,Program.bind_assoc,run_bind,run_coercion]

theorem finish_bigint (x : Int) (op : BinaryOp) (y : Int) :
    finish r (numericOp (.bigint x) op (.bigint y)) = .endWith (bigintAnswer x op y) := by
  cases op
  all_goals simp only [numericOp,bigintOp,bigintAnswer,BigInt.exponentiate,BigInt.divide,
    BigInt.remainder,bigint_left,bigint_right]
  all_goals first
    | rfl
    | (by_cases h : y < 0 <;> simp only [h,ite_true,ite_false] <;> rfl)
    | (by_cases h : y = 0 <;> simp only [h,ite_true,ite_false] <;> rfl)

theorem finish_number (x : Number) (op : BinaryOp) (y : Number) :
    finish r (numericOp (.number x) op (.number y)) =
      .done (.number (Number.Power.resolve r.power (numberOp op x y))) := by
  rw [numericOp]
  cases numberOp op x y <;> rfl

theorem run_arithmetic (x : Numeric) (op : BinaryOp) (y : Numeric) :
    run δ (finish r (numericOp x op y)) = arithmetic r x op y := by
  cases x <;> cases y
  · rw [finish_number,run_done]
    funext h final out
    simp [arithmetic,success,number_iff]
  · exact run_raise _
  · exact run_raise _
  · rw [finish_bigint]
    funext h final out
    exact propext EnvironmentRecords.finish_iff

end Ecma262.Runtime.OperatorsAudit
