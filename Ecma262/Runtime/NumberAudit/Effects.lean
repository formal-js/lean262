module

public import Ecma262.Runtime.NumberAudit.Counts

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

/-- Brand check of the actual receiver. Object arguments are inspected
only through [[NumberData]], with no proxy steps or user conversion. -/
def receiver : Value → Effect Number
  | .number n => success n
  | .object o => followed (objectSlot o) fun c =>
      match c.primitive with
      | some (.number n) => success n
      | _ => failure .typeError
  | _ => failure .typeError

theorem checked (recv : Value) : run δ (thisNumberValue recv) = receiver recv := by
  cases recv with
  | number => exact run_done _
  | object o =>
    simp only [thisNumberValue,receiver,Bind.bind,run_bind,run_read]
    congr 1
    funext c
    cases c.primitive with
    | none => exact run_raise _
    | some b => cases b <;> first | exact run_done _ | exact run_raise _
  | _ => exact run_raise _

def localized (policy : LocaleNotation Number) (x : Number) : Effect Value :=
  match policy with
  | .decimal => standard x
  | .localized _ print => success (.string (print x).val)

theorem locale (policy : LocaleNotation Number) (x : Number) :
    run δ (do return .string (← LocaleFormat.renderNumber policy x)) = localized policy x := by
  cases policy with
  | decimal => exact default_string _
  | localized => exact run_done _

/-- SnapToInteger with ~truncate~ computes the mathematical integer
before checking inclusive bounds. Non-finite inputs never provide a radix. -/
def radix (x raw : Number) : Effect Value :=
  if ok : raw.isFinite = true ∧ 2 ≤ raw.intForBits ∧ raw.intForBits ≤ 36 then
    standard x ⟨raw.intForBits.toNat,by omega⟩
  else failure .rangeError

def formatWith (x : Number) (base : Radix) : Program Value := do
  return .string (← Program.issue (.format x base)).val

theorem radix_effect (r : Realm) (x : Number) (arg : Value) :
    run δ (Program.bind (integerRadix r arg) (formatWith x)) =
    if arg = .undefined then standard x else
    followed (coercion δ (toNumber r.options arg)) (radix x) := by
  simp only [integerRadix]
  split
  · exact intrinsic (δ := δ) decimal x
  simp only [snapToInteger,Bind.bind,interpret_bind,Program.bind_assoc]
  rw [run_bind,run_coercion]
  congr 1
  funext raw
  simp only [radix,Bool.false_and,Bool.or_false,Bool.not_eq_true',Option.any_some,
    Bool.or_eq_true,decide_eq_true_eq]
  split
  · rename_i bad
    rw [dite_eq_right (show ¬(raw.isFinite = true ∧ 2 ≤ raw.intForBits ∧ raw.intForBits ≤ 36)
      by simp [bad])]
    exact run_raise _
  · rename_i finite
    split
    · rename_i bad
      rw [dite_eq_right (show ¬(raw.isFinite = true ∧ 2 ≤ raw.intForBits ∧ raw.intForBits ≤ 36)
        by omega)]
      exact run_raise _
    · have guard : 2 ≤ raw.intForBits ∧ raw.intForBits ≤ 36 := by omega
      have ok : raw.isFinite = true := by cases eq : raw.isFinite <;> simp_all
      rw [dite_eq_left (And.intro ok guard)]
      change run δ (Program.bind
        (if h : 2 ≤ raw.intForBits ∧ raw.intForBits ≤ 36 then
          pure (⟨raw.intForBits.toNat,by omega⟩ : Radix) else required none)
        (formatWith x)) = _
      rw [dite_eq_left guard]
      exact intrinsic (δ := δ) ⟨raw.intForBits.toNat,by omega⟩ x

/-- These are all effects *after* the receiver check. Only the first
argument participates, and only for the four non-reserved signatures.
For toFixed the range test is outside the match on finiteness. For
toExponential and toPrecision it is in the finite branch. -/
def body (δ : Dispatch) (r : Realm) (op : Method) (arg : Value) (x : Number) : Effect Value :=
  let convert := coercion δ (toNumber r.options arg)
  match op with
  | .value => success (.number x)
  | .locale => localized r.localeFormatPolicy.number x
  | .string => if arg = .undefined then standard x else followed convert (radix x)
  | .exponential => followed convert fun n => exponential x arg (count n)
  | .fixed => followed convert fun n => fixed x (count n)
  | .precision =>
    if arg = .undefined then standard x
    else followed convert fun n => precision x (count n)

def behavior (δ : Dispatch) (r : Realm) (op : Method) (recv arg : Value) : Effect Value :=
  followed (receiver recv) (body δ r op arg)

def afterCheck (r : Realm) (op : Method) (arg : Value) (x : Number) : Program Value :=
  match op with
  | .value => pure (.number x)
  | .locale => do return .string (← LocaleFormat.renderNumber r.localeFormatPolicy.number x)
  | .string => Program.bind (integerRadix r arg) (formatWith x)
  | .exponential => do exponentialStep x arg (← interpret (toIntegerOrInfinity r.options arg))
  | .fixed => do fixedStep x (← interpret (toIntegerOrInfinity r.options arg))
  | .precision => do
    if arg = .undefined then return .string (← formatDecimal x)
    precisionStep x (← interpret (toIntegerOrInfinity r.options arg))

theorem post (r : Realm) (op : Method) (arg : Value) (x : Number) :
    run δ (afterCheck r op arg x) = body δ r op arg x := by
  cases op with
  | value => exact run_done _
  | locale => exact locale _ _
  | string => exact radix_effect _ _ _
  | precision =>
    simp only [afterCheck,body]
    split
    · exact default_string _
    · simp only [Bind.bind,run_bind,coerced_count,followed_assoc,followed_success,precision_step]
  | fixed | exponential =>
    simp only [afterCheck,body,Bind.bind,run_bind,coerced_count,followed_assoc,
      followed_success,exponential_step,fixed_step]

theorem dispatched (r : Realm) (fn : ObjectId) (op : Method) (recv : Value)
    (args : List Value) (opts : ScriptSyntax.Options) :
    builtinCall r fn (code op) recv args opts =
      Program.bind (thisNumberValue recv) (afterCheck r op (argument args 0)) := by
  cases op <;> rfl

theorem algorithm (r : Realm) (fn : ObjectId) (op : Method) (recv : Value)
    (args : List Value) (opts : ScriptSyntax.Options) :
    run δ (builtinCall r fn (code op) recv args opts) =
    behavior δ r op recv (argument args 0) := by
  rw [dispatched,run_bind,checked]
  simp only [post,behavior]

end Ecma262.Runtime.NumberAudit
