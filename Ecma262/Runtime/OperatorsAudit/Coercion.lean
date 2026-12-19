module

public import Ecma262.Runtime.ReferenceRecords.Properties
public import Ecma262.Runtime.Syntax

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.OperatorsAudit
open ReferenceRecords

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-- Mathematical choice of a decimal rendering satisfying its conversion
relation. A nonexistent bounded witness supplies no completion. -/
def witness (α : Type) : Effect α :=
  fun h final out => final = h ∧ ∃ x, out = .ok x

/-- Expand each coercion request into its observable heap effects.
In particular the two method invocations for @@toPrimitive have
separate heaps and may independently complete abruptly. -/
def coercion (δ : Dispatch) : Eval α → Effect α
  | .done v => success v
  | .raise e => failure e
  | .get obj key next =>
    followed (method δ obj (.get key (.object obj))) fun value => coercion δ (next value)
  | .callable fn next =>
    followed (objectSlot fn) fun c => coercion δ (next c.callable)
  | .call fn recv args next =>
    followed (method δ fn (.call recv args)) fun value => coercion δ (next value)
  | .format n next =>
    followed (witness { s : JSString // n.ToString decimal s }) fun result =>
      coercion δ (next result)
  | .bigText z next =>
    followed (witness { s : JSString // BigInt.ToString z decimal s }) fun result =>
      coercion δ (next result)

variable {δ : Dispatch} {r : Realm} {h final : Heap}

private def observed : {α : Type} → Command α → Effect α
  | _,.format .. => witness _
  | _,.bigText .. => witness _
  | _,.string units => fun h final out => final = h ∧ ∃ bound, out = .ok ⟨units,bound⟩
  | _,_ => fun _ _ _ => True

private theorem observe {op : Command α} (step : Executes δ h op final out) :
    observed op h final out := by
  cases step <;> try exact True.intro
  case format => exact ⟨rfl,_,rfl⟩
  case bigText => exact ⟨rfl,_,rfl⟩
  case string => exact ⟨rfl,_,rfl⟩

theorem number_string (n : Number) :
    run δ (.issue (.format n decimal)) = witness _ := by
  funext h final out
  apply propext
  constructor
  · intro runs
    cases runs with
    | step cmd tail => cases tail; exact observe cmd
  · rintro ⟨rfl,⟨s,h⟩,rfl⟩
    exact .step (.format h) .done

theorem bigint_string (n : Int) :
    run δ (.issue (.bigText n decimal)) = witness _ := by
  funext h final out
  apply propext
  constructor
  · intro runs
    cases runs with
    | step cmd tail => cases tail; exact observe cmd
  · rintro ⟨rfl,⟨s,h⟩,rfl⟩
    exact .step (.bigText h) .done

theorem no_string (large : 2^53 ≤ units.length) :
    run δ (buildString units) = unavailable := by
  funext h final out
  apply propext
  apply iff_false_intro
  intro runs
  cases runs with
  | step cmd tail =>
    cases tail
    obtain ⟨_,bound,_⟩ := observe cmd
    exact Nat.not_lt.mpr large bound

theorem run_coercion (e : Eval α) : run δ (interpret e) = coercion δ e := by
  induction e <;>
    simp only [coercion,interpret,Runtime.get,Bind.bind,run_bind,run_done,run_raise,
      run_invoke,run_read,number_string,bigint_string, *]

theorem coercion_bind (e : Eval α) (k : α → Eval β) :
    coercion δ (Eval.bind e k) = followed (coercion δ e) (fun x => coercion δ (k x)) := by
  rw [← run_coercion,interpret_bind,run_bind]
  simp only [run_coercion]

theorem primitive_fixed (p : Primitive) (hint : Hint) :
    toPrimitive r.options p.val hint = .done p := by
  rcases p with ⟨(_|_|_|_|_|_|_|_),proof⟩ <;> first | rfl | exact False.elim (proof rfl)

theorem primitive_numeric (p : Primitive) :
    toNumeric r.options p.val = numericOf r.options p := by
  rw [toNumeric,primitive_fixed]; rfl

theorem primitive_string (p : Primitive) : toJSString r.options p.val = stringOf p := by
  rw [toJSString,primitive_fixed]; rfl

theorem numeric_hint (x : Value) :
    coercion δ (toNumeric r.options x) =
      followed (coercion δ (toPrimitive r.options x .number))
        (fun p => coercion δ (numericOf r.options p)) :=
  coercion_bind _ _

end Ecma262.Runtime.OperatorsAudit
