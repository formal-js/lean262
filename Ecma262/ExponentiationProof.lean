module

public import Ecma262.RoundingProof.Grid
public import Ecma262.Runtime.FunctionExecution
public import Ecma262.Runtime.Laws

@[expose] public section

namespace Ecma262.Number.Power
set_option exponentiation.threshold 2200

/-- At binary64 scale the absolute mathematical value is ticks / 2^1074.
The sign of an integer does not affect whether it is odd. -/
def Integral : Number → Prop
  | .finite _ m => ∃ k : Nat, ticks m = k * scale
  | _ => False

def OddIntegral : Number → Prop
  | .finite _ m => ∃ k : Nat, ticks m = (2*k+1) * scale
  | _ => False

theorem integral_iff (x : Number) : x.isIntegral = true ↔ Integral x := by
  cases x with
  | nan | inf => simp [isIntegral,Integral]
  | finite s m =>
    simp only [isIntegral,beq_iff_eq,Integral]
    constructor
    · intro h
      exact ⟨ticks m / scale,(Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)).symm⟩
    · rintro ⟨k,eq⟩
      rw [eq,Nat.mul_mod_left]

theorem odd_iff (s : Bool) (m : Magnitude) :
    ((finite s m).isIntegral && ticks m / scale % 2 == 1) = true ↔ OddIntegral (.finite s m) := by
  simp only [Bool.and_eq_true,integral_iff,beq_iff_eq,Integral,OddIntegral]
  have pos : 0 < scale := by decide
  constructor
  · rintro ⟨⟨k,eq⟩,odd⟩
    rw [eq,Nat.mul_div_cancel k pos] at odd
    exact ⟨k/2,by rw [show 2*(k/2)+1 = k by omega,eq]⟩
  · rintro ⟨k,eq⟩
    exact ⟨⟨_,eq⟩,by rw [eq,Nat.mul_div_cancel _ pos]; omega⟩

/-- Beyond the last consecutive integer, all binary64 exponents have
an even integer magnitude. This includes both signs of the largest finite
value. -/
theorem large_even (s : Bool) (m : Magnitude) (large : 2^53 * scale ≤ ticks m) :
    Integral (.finite s m) ∧ ¬ OddIntegral (.finite s m) := by
  have lower : 1076 * 2^52 ≤ m.val := by
    apply Decidable.byContradiction
    intro low
    have h := Rounding.grid_strict (Nat.lt_of_not_le low)
    rw [Rounding.grid_finite,show Rounding.grid (1076 * 2^52) = 2^53 * scale by decide] at h
    exact Nat.not_lt.mpr large h
  have parity : ∃ k, ticks m = (2*k) * scale := by
    let e := m.val / 2^52
    have size : 1076 ≤ e := by unfold e; omega
    refine ⟨(2^52 + m.val % 2^52) * 2^(e-1076),?_⟩
    change (if e = 0 then m.val else (2^52 + m.val % 2^52) * 2^(e-1)) = _
    rw [ite_eq_right (by omega),show e-1 = (e-1076)+1+1074 by omega,
      Nat.pow_add,Nat.pow_succ 2 (e-1076),← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm _ 2]
    rfl
  obtain ⟨k,eq⟩ := parity
  refine ⟨⟨_,eq⟩,?_⟩
  rintro ⟨l,h⟩
  have := Nat.eq_of_mul_eq_mul_right (show 0 < scale by decide) (eq.symm.trans h)
  omega

theorem fraction_not_integral (s : Bool) (m : Magnitude) (nz : m ≠ 0) (lt : ticks m < scale) :
    ¬ Integral (.finite s m) := by
  rintro ⟨k,eq⟩
  have positive := ticks_positive m nz
  cases k with
  | zero => rw [eq,Nat.zero_mul] at positive; omega
  | succ n => rw [eq,Nat.succ_mul] at lt; omega

instance (x : Number) : Decidable (Integral x) :=
  decidable_of_iff _ (integral_iff x)
instance (x : Number) : Decidable (OddIntegral x) :=
  match x with
  | .finite s m => decidable_of_iff _ (odd_iff s m)
  | .nan | .inf _ => isFalse (by simp [OddIntegral])

/-- Positive finite values are tested by the signed numerator. -/
def positive : Number → Bool
  | .inf false => true
  | .finite s m => decide (0 < signed s (ticks m))
  | _ => false

theorem positive_iff (y : Number) :
    (lessThan zero y == some true) = positive y := by
  cases y with
  | nan => rfl
  | inf s => cases s <;> rfl
  | finite s m =>
    change (some (decide ((0 : Int) < signed s (ticks m))) == some true) = _
    simp [positive]

/-- Number::exponentiate, in the order of the numbered cases. The final
request carries the operands and leaves only the implementation-approximated
result open. No numerical error bound is required by the draft. -/
def steps (x y : Number) : Power :=
  if y = .nan then .exact .nan
  else if y = zero ∨ y = negZero then .exact one
  else match x with
  | .nan => .exact .nan
  | .inf false => .exact (if positive y then .inf false else zero)
  | .inf true =>
    if positive y then .exact (if OddIntegral y then .inf true else .inf false)
    else .exact (if OddIntegral y then negZero else zero)
  | .finite s m =>
    if m = 0 then
      if !s then .exact (if positive y then zero else .inf false)
      else if positive y then .exact (if OddIntegral y then negZero else zero)
      else .exact (if OddIntegral y then .inf true else .inf false)
    else if y = .inf false then
      if ticks m > scale then .exact (.inf false)
      else if ticks m = scale then .exact .nan else .exact zero
    else if y = .inf true then
      if ticks m > scale then .exact zero
      else if ticks m = scale then .exact .nan else .exact (.inf false)
    else if signed s (ticks m) < 0 ∧ ¬ Integral y then .exact .nan
    else .approximate x y

theorem exponent_priority (x : Number) (s : Bool) :
    x.exponentiate .nan = .exact .nan ∧
    x.exponentiate (.finite s 0) = .exact one := ⟨rfl,rfl⟩

theorem finite_nonzero (a b : Bool) (m n : Magnitude) (hm : m ≠ 0) (hn : n ≠ 0) :
    (finite a m).exponentiate (.finite b n) = steps (.finite a m) (.finite b n) := by
  have pos := ticks_positive m hm
  cases a <;> cases h : (finite b n).isIntegral <;>
    simp [exponentiate,isNaN,isZero,steps,zero,negZero,hm,hn,signed,← integral_iff,h] <;> omega

theorem infinite_exponent (s b : Bool) (m : Magnitude) (hm : m ≠ 0) :
    (finite s m).exponentiate (.inf b) = steps (.finite s m) (.inf b) := by
  cases b <;>
    simp [exponentiate,isNaN,isZero,steps,hm,zero,negZero] <;>
      repeat' first | rfl | omega | split

theorem exceptional_base (s : Bool) (y : Number) (ok : y.isNaN = false) (nz : y.isZero = false) :
    (inf s).exponentiate y = steps (.inf s) y ∧
    (finite s 0).exponentiate y = steps (.finite s 0) y := by
  have ne : y ≠ .nan := by rintro rfl; contradiction
  have ne1 : y ≠ zero := by rintro rfl; contradiction
  have ne2 : y ≠ negZero := by rintro rfl; contradiction
  have parity (b : Bool) (n : Magnitude) :
      ((finite b n).isIntegral && ticks n / scale % 2 == 1) = decide (OddIntegral (.finite b n)) := by
    rw [Bool.eq_iff_iff,decide_eq_true_eq,odd_iff]
  simp only [steps,exponentiate,ok,nz,ne,ne1,ne2,positive_iff]
  cases y with
  | nan => exact False.elim (ne rfl)
  | inf b => cases s <;> cases b <;> simp [OddIntegral,positive,zero]
  | finite b n =>
    cases s <;> cases p : positive (.finite b n) <;> by_cases odd : OddIntegral (.finite b n) <;>
      simp [parity,odd,zero,negZero]

theorem all_cases (x y : Number) : x.exponentiate y = steps x y := by
  by_cases nan : y = .nan
  · subst y; rfl
  by_cases zeroCase : y = zero ∨ y = negZero
  · rcases zeroCase with rfl | rfl <;> rfl
  have ok : y.isNaN = false := by cases y <;> first | rfl | exact False.elim (nan rfl)
  have nz : y.isZero = false := by
    cases y with
    | nan | inf => rfl
    | finite s m =>
      cases s <;> simp [zero,negZero] at zeroCase <;> simp [isZero,zeroCase]
  cases x with
  | nan => simp [steps,nan,zeroCase,exponentiate,ok,nz]
  | inf a => exact (exceptional_base a y ok nz).1
  | finite a m =>
    by_cases hm : m = 0
    · subst m; exact (exceptional_base a y ok nz).2
    cases y with
    | nan => exact False.elim (nan rfl)
    | inf b => exact infinite_exponent a b m hm
    | finite b n => exact finite_nonzero a b m n hm (by simpa [isZero] using nz)

/-- Steps 8, 11 and 12 delimit the exact domain of the last step. -/
def Eligible : Number → Number → Prop
  | .finite s m, .finite t n =>
    m ≠ 0 ∧ n ≠ 0 ∧ (0 < signed s (ticks m) ∨ Integral (.finite t n))
  | _,_ => False

theorem request_iff (x y u v : Number) :
    x.exponentiate y = .approximate u v ↔ Eligible x y ∧ x = u ∧ y = v := by
  cases x <;> cases y <;> simp [exponentiate,Eligible,isNaN,isZero]
  case finite.finite a m b n =>
    by_cases hm : m = 0
    · simp [hm]; split <;> simp
    have pos := ticks_positive m hm
    cases a <;> cases hi : (finite b n).isIntegral <;>
      simp [hm,signed,← integral_iff,hi,pos] <;> split <;> simp_all <;> omega
  all_goals repeat' first | split | simp

abbrev Policy := Number → Number → Number

def resolve (f : Policy) : Power → Number
  | .exact n => n
  | .approximate x y => f x y

def result (f : Policy) (x y : Number) := resolve f (steps x y)

theorem result_of_eligible (x y : Number) (ok : Eligible x y) (f : Policy) :
    result f x y = f x y := by
  rw [result,← all_cases,(request_iff x y x y).mpr ⟨ok,rfl,rfl⟩]; rfl

/-- Outside the step 13 domain every implementation must give the same
Number value, including its zero sign. Inside it the spec permits different
implementations to disagree. -/
theorem policy_independent_iff (x y : Number) :
    (∀ f g : Policy, result f x y = result g x y) ↔ ¬ Eligible x y := by
  constructor
  · intro same ok
    specialize same (fun _ _ => .nan) (fun _ _ => .inf true)
    rw [result_of_eligible x y ok,result_of_eligible x y ok] at same
    contradiction
  · intro no f g
    unfold result
    rw [← all_cases]
    cases h : x.exponentiate y with
    | exact => rfl
    | approximate u v => exact False.elim (no ((request_iff _ _ _ _).mp h).1)

end Ecma262.Number.Power

namespace Ecma262.BigInt

/-- BigInt::exponentiate, including the separate 0⁰ case. -/
def powerSteps (x y : Int) : Result Int :=
  if y < 0 then .error .rangeError
  else if x = 0 ∧ y = 0 then .ok 1
  else .ok (x ^ y.toNat)

theorem power_steps (x y : Int) : exponentiate x y = powerSteps x y := by
  unfold exponentiate powerSteps
  split
  · rfl
  split
  next h => simp [h.2]
  · rfl

theorem power_range_error (x y : Int) (e : Fault) :
    exponentiate x y = .error e ↔ y < 0 ∧ e = .rangeError := by
  unfold exponentiate
  split <;> simp_all [eq_comm] <;> omega

theorem power_value (x y z : Int) :
    exponentiate x y = .ok z ↔ 0 ≤ y ∧ z = x ^ y.toNat := by
  unfold exponentiate
  split <;> simp_all [eq_comm] <;> omega

end Ecma262.BigInt

namespace Ecma262.Runtime.Power
open Number.Power

set_option maxRecDepth 4096

/-- Math.pow uses ToNumber on the base and then the exponent. Even when
the base is NaN the second conversion can throw. -/
theorem math_steps (cfg : RealmOptions) (x y : Value) :
    Math.pow cfg x y = (do
      let a ← toNumber cfg x
      let b ← toNumber cfg y
      return steps a b) := by
  simp only [Math.pow,all_cases]

def mathProgram (r : Realm) (x y : Value) : Program Value := do
  let a ← interpret (toNumber r.options x)
  let b ← interpret (toNumber r.options y)
  return .number (result r.power a b)

theorem math_dispatch (r : Realm) (args : List Value) :
    mathMethod r .pow args = mathProgram r (argument args 0) (argument args 1) := by
  simp only [mathMethod,math_steps,mathProgram,
    show @Bind.bind Eval _ _ _ = @Eval.bind _ _ from rfl,
    show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,
    interpret_bind,Program.bind_assoc]
  congr 1
  funext a
  congr 1
  funext b
  unfold result
  cases steps a b <;> rfl

theorem builtin_dispatch (r : Realm) (fn : ObjectId) (recv : Value) (args : List Value)
    (opts : ScriptSyntax.Options := {}) :
    builtinCall r fn (.math .pow) recv args opts =
      mathProgram r (argument args 0) (argument args 1) := math_dispatch r args

/-- The operator's ToNumeric conversions allow BigInts. A mixed pair
raises TypeError before the sign of a BigInt exponent can matter. -/
def dispatch (f : Policy) : Ecma262.Numeric → Ecma262.Numeric → Program Value
  | .number x, .number y => .done (.number (result f x y))
  | .bigint x, .bigint y =>
    match BigInt.powerSteps x y with
    | .error e => .raise e
    | .ok z => .done (.bigint z)
  | _,_ => .raise .typeError

def operatorProgram (r : Realm) (x y : Value) : Program Value := do
  let a ← interpret (toNumeric r.options x)
  let b ← interpret (toNumeric r.options y)
  dispatch r.power a b

theorem operator_dispatch (r : Realm) (x y : Value) :
    binaryResult r x .pow y = operatorProgram r x y := by
  have conversion : applyStringOrNumericBinaryOperator r.options x .pow y =
      Eval.bind (toNumeric r.options x) (fun a =>
        Eval.bind (toNumeric r.options y) (fun b => numericOp a .pow b)) := rfl
  simp only [binaryResult,conversion,operatorProgram,
    show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,
    interpret_bind,Program.bind_assoc]
  congr 1
  funext a
  congr 1
  funext b
  cases a <;> cases b <;> try rfl
  · rename_i x y
    simp only [numericOp,numberOp,dispatch,result,all_cases]
    cases steps x y <;> rfl
  · rename_i x y
    simp only [numericOp,bigintOp,dispatch,BigInt.power_steps]
    cases BigInt.powerSteps x y <;> rfl

theorem same_number_result (r : Realm) (x y : Number) (extra : List Value) :
    binaryResult r (.number x) .pow (.number y) = .done (.number (result r.power x y)) ∧
    mathMethod r .pow (.number x :: .number y :: extra) =
      .done (.number (result r.power x y)) := by
  rw [operator_dispatch,math_dispatch]
  exact ⟨rfl,rfl⟩

theorem bigint_result (r : Realm) (x y : Int) :
    binaryResult r (.bigint x) .pow (.bigint y) =
      (if y < 0 then .raise .rangeError else .done (.bigint (x ^ y.toNat))) ∧
    mathMethod r .pow [.bigint x,.bigint y] = .raise .typeError := by
  rw [operator_dispatch,math_dispatch]
  refine ⟨?_,rfl⟩
  change dispatch r.power (.bigint x) (.bigint y) = _
  rw [dispatch,← BigInt.power_steps,BigInt.exponentiate]
  by_cases neg : y < 0 <;> simp [neg]

theorem mixed (r : Realm) (x : Number) (z : Int) :
    binaryResult r (.number x) .pow (.bigint z) = .raise .typeError ∧
    binaryResult r (.bigint z) .pow (.number x) = .raise .typeError := ⟨rfl,rfl⟩

/-- Both operand expressions are evaluated before numeric conversion starts. -/
theorem operator_syntax (r : Realm) (x y : Syntax.Expr) :
    Syntax.infixExpr .ExponentiationExpression x [42,42] y =
      .ok (Syntax.result (.binary x.code .pow y.code)) ∧
    (IR.Code.binary x.code .pow y.code).denote r = (do return .value (← (do
        let a ← evalValue r (x.eval r)
        let b ← evalValue r (y.eval r)
        operatorProgram r a b : Program Value))) := by
  refine ⟨rfl,?_⟩
  change (do return .value (← binaryExpression r (x.eval r) .pow (y.eval r)) : Evaluation) = _
  simp only [binaryExpression,operator_dispatch]

theorem assignment_syntax (r : Realm) (x y : Syntax.Expr) (valid : x.target = .simple) :
    Syntax.infixExpr .AssignmentExpression x [42,42,61] y =
      .ok (Syntax.result (.compoundAssign x.code false .pow y.code)) ∧
    (IR.Code.compoundAssign x.code false .pow y.code).denote r = (do return .value (← (do
        let (a,ref) ← readOperand r (← x.eval r)
        let z ← operatorProgram r a (← evalValue r (y.eval r))
        putValue r ref z
        return z : Program Value))) := by
  refine ⟨?_,?_⟩
  · cases x
    simp only at valid
    subst_vars
    rfl
  change (do return .value (← compoundAssign r (x.eval r) false .pow (y.eval r)) : Evaluation) = _
  simp only [compoundAssign,operator_dispatch]
  rfl

/-- A call of the actual built-in under ECMAScript dispatch runs the two
ToNumber conversions in the callee realm. This equality includes the
abrupt-completion path and the execution-context wrapper. -/
theorem call_body (r caller : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (sortPolicy : Option Sort.Policy) (stack : List ExecutionContext) (fn : ObjectId) (cell : Cell)
    (tag : cell.flavor = .builtin (.math .pow)) (realm : cell.realm = some r)
    (recv : Value) (args : List Value) :
    (ecmaDispatch caller opts host sortPolicy).body stack fn cell (.call recv args) =
      some (withContext {realm := r, function := some fn} (exposeThrow r
        (mathProgram r (argument args 0) (argument args 1)))) := by
  simp [ecmaDispatch,runtimeDispatch,tag,builtinBody,realm,builtin_dispatch]

theorem call_numbers (r caller : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (sortPolicy : Option Sort.Policy) (h : Heap) (fn : ObjectId) (cell : Cell)
    (found : h.objects fn = some cell) (tag : cell.flavor = .builtin (.math .pow))
    (realm : cell.realm = some r) (recv : Value) (x y : Number) (extra : List Value) :
    Runs (ecmaDispatch caller opts host sortPolicy) h
      (invoke fn (.call recv (.number x :: .number y :: extra))) h
      (.ok (.number (result r.power x y))) := by
  let ctx : ExecutionContext := {realm := r, function := some fn}
  let start := {h with contexts := ctx :: h.contexts}
  refine .step (.invoke found (call_body r caller opts host sortPolicy _ fn cell tag realm _ _)
    (withContext_restores _ h start ctx _ _ ?_)) .done
  exact Runs.expose_normal r .done

end Ecma262.Runtime.Power
