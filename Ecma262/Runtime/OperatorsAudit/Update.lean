module

public import Ecma262.Runtime.OperatorsAudit.Binary

@[expose] public section

namespace Ecma262.Runtime.OperatorsAudit
open ReferenceRecords

set_option maxRecDepth 2048
set_option maxHeartbeats 800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r : Realm} {h final : Heap} {expr : Evaluation}
  {web increment post : Bool} {err : Abrupt} {result : Value}

def unitOf : Numeric → Numeric
  | .number _ => .number .one
  | .bigint _ => .bigint 1

def direction (increment : Bool) : BinaryOp := if increment then .add else .sub

theorem number_one : Number.ofInt 1 = .one := by decide +kernel

/-- A typed unit is chosen only after the original value has been
coerced. Arithmetic uses the same relations as the corresponding
binary operators and cannot throw, even at the Number boundaries. -/
theorem changed_iff (old : Numeric) (increment : Bool) :
    arithmetic r old (direction increment) (unitOf old) =
      success (changed increment old) := by
  funext h final out
  cases old <;> cases increment <;>
    simp [arithmetic,unitOf,direction,NumberResult,Number.add_iff,Number.subtract_iff,
      bigintAnswer,success,changed,BigInt.add,BigInt.subtract,number_one]

def writeBack (δ : Dispatch) (r : Realm) (expr : Evaluation)
    (web increment post : Bool) : Effect Value :=
  followed (run δ expr) fun target =>
    if web then failure .referenceError else
    followed (ReferenceRecords.get δ r target) fun (v,ref) =>
    followed (coercion δ (toNumeric r.options v)) fun old =>
    followed (arithmetic r old (direction increment) (unitOf old)) fun new =>
    followed (put δ r ref new) fun _ =>
      success (if post then before old else new)

theorem run_writeBack (expr : Evaluation) (web increment post : Bool) :
    run δ (update r expr web increment post) = writeBack δ r expr web increment post := by
  simp only [run_update,writeBack,updateAction,run_coercion,changed_iff,followed_success]

/-- The optional web branch still evaluates its target. A thrown value
escapes unchanged, while any normal result leads to ReferenceError.
Neither branch accesses the value of a resulting reference. -/
theorem web_iff :
    Runs δ h (update r expr true increment post) final out ↔
      (∃ target, Runs δ h expr final (.ok target)) ∧ out = .error (.fault .referenceError) ∨
      (∃ e, Runs δ h expr final (.error e) ∧ out = .error e) := by
  change run δ _ h final _ ↔ _
  rw [run_update]
  simp [updateAction,followed,ReferenceRecords.failure,run]
  grind

/-- The final heap is exactly the heap of the first failing step.
This includes a setter that mutates the heap before throwing, and
a failed strict-mode write after successful arithmetic. -/
theorem update_error :
    Runs δ h (update r expr false increment post) final (.error err) ↔
      Runs δ h expr final (.error err) ∨
      ∃ evaluated target, Runs δ h expr evaluated (.ok target) ∧
        (ReferenceRecords.get δ r target evaluated final (.error err) ∨
          ∃ readDone v ref, ReferenceRecords.get δ r target evaluated readDone (.ok (v,ref)) ∧
            (coercion δ (toNumeric r.options v) readDone final (.error err) ∨
              ∃ converted old, coercion δ (toNumeric r.options v) readDone converted (.ok old) ∧
                put δ r ref (changed increment old) converted final (.error err))) := by
  change run δ _ h final _ ↔ _
  rw [run_update]
  simp [updateAction,run_coercion,followed_error,success,Prod.exists,run]

theorem error_agreement :
    Runs δ h (update r expr web increment true) final (.error err) ↔
    Runs δ h (update r expr web increment false) final (.error err) := by
  cases web
  · rw [update_error,update_error]
  · rw [web_iff,web_iff]

/-- Both forms share this precise sequence of successful effects. The
old value here is numeric, even when the reference held a String or an
object, and the write uses the reference as modified by GetValue. -/
def written (δ : Dispatch) (r : Realm) (expr : Evaluation) (increment : Bool)
    (h final : Heap) (old : Numeric) :=
  ∃ evaluated target readDone v ref converted,
    Runs δ h expr evaluated (.ok target) ∧
    ReferenceRecords.get δ r target evaluated readDone (.ok (v,ref)) ∧
    coercion δ (toNumeric r.options v) readDone converted (.ok old) ∧
    put δ r ref (changed increment old) converted final (.ok ())

theorem update_normal :
    Runs δ h (update r expr false increment post) final (.ok result) ↔
      ∃ old, written δ r expr increment h final old ∧
        result = if post then before old else changed increment old := by
  change run δ _ h final _ ↔ _
  rw [run_update]
  simp only [updateAction, Bool.false_eq_true,ite_false,run_coercion,followed_ok,success,
    Except.ok.injEq,run,written]
  constructor
  · rintro ⟨a,x,ev,b,⟨v,ref⟩,read,c,old,conv,d,⟨⟩,write,rfl,eq⟩
    exact ⟨old,⟨a,x,b,v,ref,c,ev,read,conv,write⟩,eq⟩
  · rintro ⟨old,⟨a,x,b,v,ref,c,ev,read,conv,write⟩,eq⟩
    exact ⟨a,x,ev,b,(v,ref),read,c,old,conv,final,(),write,rfl,eq⟩

theorem normal_agreement
    (ok : Runs δ h (update r expr false increment true) final (.ok result)) :
    ∃ old, result = before old ∧
      Runs δ h (update r expr false increment false) final (.ok (changed increment old)) := by
  obtain ⟨old,w,eq⟩ := update_normal.mp ok
  exact ⟨old,eq,update_normal.mpr ⟨old,w,rfl⟩⟩

end Ecma262.Runtime.OperatorsAudit
