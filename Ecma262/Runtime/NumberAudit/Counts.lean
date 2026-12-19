module

public import Ecma262.Runtime.NumberAudit.Layouts

@[expose] public section

namespace Ecma262.Runtime.NumberAudit
open NumberFormat ReferenceRecords
open WeakConstructors (Entry enter wrap)
open OperatorsAudit (coercion run_coercion followed_assoc)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {args : List Value}
  {fn err : ObjectId} {op : Method} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv v arg : Value} {x y : Number} {m : Magnitude}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- ToIntegerOrInfinity truncates finite arguments toward zero and
converts NaN and either signed zero to the mathematical integer 0.
Here the arithmetic is over the exact binary64 ticks. -/
def count : Number → Extended
  | .inf neg => .inf neg
  | .nan => .finite 0
  | .finite neg mag => .finite (Number.signed neg (Number.ticks mag / Number.scale))

theorem coerced_count (arg : Value) :
    run δ (interpret (toIntegerOrInfinity r.options arg)) =
    followed (coercion δ (toNumber r.options arg)) fun n => success (count n) := by
  rw [run_coercion]
  unfold toIntegerOrInfinity
  simp only [Bind.bind,OperatorsAudit.coercion_bind]
  congr 1
  funext n
  cases n <;> rfl

def permitted (lo : Nat) (amount : Extended) (onCount : Nat → Effect Value) : Effect Value :=
  match amount with
  | .inf _ => failure .rangeError
  | .finite z =>
    if lo ≤ z ∧ z ≤ 100 then onCount z.toNat else failure .rangeError

theorem counted (lo : Nat) (amount : Extended) (p : Nat → Program Value)
    (q : Nat → Effect Value) (agree : ∀ n, lo ≤ n → n ≤ 100 → run δ (p n) = q n) :
    run δ (Program.bind (checkCount lo amount) p) = permitted lo amount q := by
  cases amount with
  | inf => exact run_raise _
  | finite z =>
    simp only [permitted,checkCount]
    split
    · rename_i bad
      rw [ite_eq_right (show ¬((lo : Int) ≤ z ∧ z ≤ 100) by omega)]
      exact run_raise _
    · rw [ite_eq_left (show (lo : Int) ≤ z ∧ z ≤ 100 by omega)]
      exact agree _ (by omega) (by omega)

def fixed (x : Number) (amount : Extended) : Effect Value :=
  permitted 0 amount fun f =>
    match x with
    | .finite neg m =>
      if Number.ticks m ≥ 10^21 * Number.scale then render (fallback neg m)
      else render (signed neg m (FixedLayout m f))
    | _ => standard x

def exponential (x : Number) (arg : Value) (amount : Extended) : Effect Value :=
  match x with
  | .finite neg m =>
    permitted 0 amount fun f =>
      if arg = .undefined ∧ m ≠ 0 then render (signed neg m (ShortestLayout m))
      else render (signed neg m (ExponentialLayout m f))
  | _ => standard x

def precision (x : Number) (amount : Extended) : Effect Value :=
  match x with
  | .finite neg m =>
    permitted 1 amount fun p => render (signed neg m (PrecisionLayout m p))
  | _ => standard x

def fixedStep (x : Number) (amount : Extended) : Program Value := do
  let f ← checkCount 0 amount
  let .finite neg m := x | return .string (← formatDecimal x)
  let body ← if Number.ticks m ≥ 10^21 * Number.scale then do
    pure (← formatDecimal (.finite false m)).val
    else pure (fixedUnits m f)
  return .string (← buildString (sign neg m ++ body))

def exponentialStep (x : Number) (arg : Value) (amount : Extended) : Program Value := do
  let .finite neg m := x | return .string (← formatDecimal x)
  let f ← checkCount 0 amount
  let body ← if arg = .undefined ∧ m ≠ 0 then shortestExponential m
             else pure (exponentialUnits m f)
  return .string (← buildString (sign neg m ++ body))

def precisionStep (x : Number) (amount : Extended) : Program Value := do
  let .finite neg m := x | return .string (← formatDecimal x)
  let p ← checkCount 1 amount
  return .string (← buildString (sign neg m ++ precisionUnits m p))

theorem fixed_step (x : Number) (amount : Extended) : run δ (fixedStep x amount) = fixed x amount := by
  unfold fixedStep fixed
  apply counted
  intro f _ _
  cases x with
  | nan | inf => exact default_string _
  | finite neg m =>
    simp only
    split
    · exact build_fallback neg m
    · exact build_fixed neg m f

theorem exponential_step (x : Number) (arg : Value) (amount : Extended) :
    run δ (exponentialStep x arg amount) = exponential x arg amount := by
  cases x with
  | nan | inf => exact default_string _
  | finite neg m =>
    simp only [exponentialStep,exponential,Bind.bind]
    apply counted
    intro f _ _
    split
    · exact build_shortest neg m
    · exact build_exponential neg m f

theorem precision_step (x : Number) (amount : Extended) :
    run δ (precisionStep x amount) = precision x amount := by
  cases x with
  | nan | inf => exact default_string _
  | finite neg m =>
    simp only [precisionStep,precision,Bind.bind]
    apply counted
    exact fun p pos _ => build_precision _ _ p pos

end Ecma262.Runtime.NumberAudit
