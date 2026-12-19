module

public import Ecma262.Runtime.ParseGlobalsAudit.Float
public import Ecma262.Runtime.ParseGlobalsAudit.Integer
public import Ecma262.Runtime.Builtins
public import Ecma262.Runtime.OperatorsAudit.Coercion
public import Ecma262.ValueDomain.Numeric

@[expose] public section

/-!
Global parseFloat and parseInt, pinned draft lines 30459–30510.
Theorems cover all strings, all Realm choices, both successful and
abrupt argument conversions, and dispatch through builtinCall.
-/

namespace Ecma262.Runtime.ParseGlobalsAudit
open ParseGlobals ReferenceRecords OperatorsAudit ValueDomain

variable {δ : Dispatch} {r : Realm} {h final : Heap}

/-- The implementation projection from a returned ToInt32 Number is
its mathematical value. This includes non-numeric inputs, where getting
the Number in the first place may have called user code. -/
theorem radix_math {x : Value} {b : Number}
    (ok : coercion δ (toInt32 r.options x) h final (.ok b)) :
    mathematical (.number b) = some (Real.ofInt b.intForBits) := by
  simp only [toInt32,fixedNumber,Bind.bind,coercion_bind,followed_ok] at ok
  obtain ⟨_,i,_,value⟩ := ok
  let z := toFixedSizeInteger i true 32 (by decide)
  have eq : b = Number.ofInt z := Except.ok.inj value.2
  have bound : z.natAbs ≤ 2^53 := by
    unfold z
    cases i with
    | inf => change (0:Int).natAbs ≤ 2^53; decide
    | finite m =>
      simp [toFixedSizeInteger]
      split <;> omega
  rw [eq]
  exact integral_value _ ((integral_iff _).mpr ⟨_,ofInt_representable z bound⟩)

/-- parseFloat starts by requesting ToString. All following operations
leave the resulting heap untouched. -/
theorem run_parseFloat (δ : Dispatch) (r : Realm) (x : Value) :
    run δ (ParseGlobals.parseFloat r x) =
    followed (coercion δ (toJSString r.options x))
      (fun s h final out => final = h ∧ ∃ n, FloatResult r.options.roundUp s n ∧
        out = .ok (.number n)) := by
  simp only [ParseGlobals.parseFloat,Bind.bind,run_bind,run_coercion,Pure.pure,run_done,
    parse_float_iff,exists_eq_left']
  rfl

theorem run_parseInt (δ : Dispatch) (r : Realm) (x radix : Value) :
    run δ (ParseGlobals.parseInt r x radix) =
    followed (coercion δ (toJSString r.options x)) fun s =>
    followed (coercion δ (toInt32 r.options radix)) fun b h final out =>
      final = h ∧ ∃ n, IntResult r.parseIntPolicy s b.intForBits n ∧ out = .ok (.number n) := by
  simp only [ParseGlobals.parseInt,Bind.bind,run_bind,run_coercion,Pure.pure,run_done,
    parse_int_iff,exists_eq_left']
  rfl

theorem parseFloat_call (fn : ObjectId) (recv : Value) (args : List Value)
    (opts : ScriptSyntax.Options) (v : Value) :
    Runs δ h (builtinCall r fn (.globalFn .parseFloat) recv args opts) final (.ok v) ↔
      ∃ s n, coercion δ (toJSString r.options (argument args 0)) h final (.ok s) ∧
        FloatResult r.options.roundUp s n ∧ v = .number n := by
  change run δ (ParseGlobals.parseFloat r (argument args 0)) h final _ ↔ _
  simp only [run_parseFloat,followed_ok,Except.ok.injEq]
  constructor
  · rintro ⟨_,s,ok,rfl,n,hv,rfl⟩
    exact ⟨s,n,ok,hv,rfl⟩
  rintro ⟨s,n,ok,hv,rfl⟩
  exact ⟨_,s,ok,rfl,n,hv,rfl⟩

theorem parseFloat_error (fn : ObjectId) (recv : Value) (args : List Value)
    (opts : ScriptSyntax.Options) (err : Abrupt) :
    Runs δ h (builtinCall r fn (.globalFn .parseFloat) recv args opts) final (.error err) ↔
      coercion δ (toJSString r.options (argument args 0)) h final (.error err) := by
  change run δ (ParseGlobals.parseFloat r (argument args 0)) h final _ ↔ _
  simp [run_parseFloat,followed_error]

theorem parseInt_call (fn : ObjectId) (recv : Value) (args : List Value)
    (opts : ScriptSyntax.Options) (v : Value) :
    Runs δ h (builtinCall r fn (.globalFn .parseInt) recv args opts) final (.ok v) ↔
      ∃ mid s b radixMV n,
        coercion δ (toJSString r.options (argument args 0)) h mid (.ok s) ∧
        coercion δ (toInt32 r.options (argument args 1)) mid final (.ok b) ∧
        mathematical (.number b) = some (Real.ofInt radixMV) ∧
        IntResult r.parseIntPolicy s radixMV n ∧ v = .number n := by
  change run δ (ParseGlobals.parseInt r (argument args 0) (argument args 1)) h final _ ↔ _
  simp only [run_parseInt,followed_ok,Except.ok.injEq]
  constructor
  · rintro ⟨mid,s,str,_,b,base,rfl,n,hv,rfl⟩
    exact ⟨mid,s,b,_,n,str,base,radix_math base,hv,rfl⟩
  rintro ⟨mid,s,b,radixMV,n,str,base,value,hv,rfl⟩
  have eq := Real.ofInt_inj.mp (Option.some.inj ((radix_math base).symm.trans value))
  exact ⟨mid,s,str,final,b,base,rfl,n,eq.symm ▸ hv,rfl⟩

/-- Even for an empty input, ToInt32 can throw. It is requested only
after ToString completes normally, using the heap that ToString left. -/
theorem parseInt_error (fn : ObjectId) (recv : Value) (args : List Value)
    (opts : ScriptSyntax.Options) (err : Abrupt) :
    Runs δ h (builtinCall r fn (.globalFn .parseInt) recv args opts) final (.error err) ↔
      coercion δ (toJSString r.options (argument args 0)) h final (.error err) ∨
      ∃ mid s, coercion δ (toJSString r.options (argument args 0)) h mid (.ok s) ∧
        coercion δ (toInt32 r.options (argument args 1)) mid final (.error err) := by
  change run δ (ParseGlobals.parseInt r (argument args 0) (argument args 1)) h final _ ↔ _
  simp [run_parseInt,followed_error]

end Ecma262.Runtime.ParseGlobalsAudit
