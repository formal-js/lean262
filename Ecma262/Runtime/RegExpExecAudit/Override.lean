module

public import Ecma262.Runtime.RegExpExecAudit.LastIndex

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpExecAudit
open ReferenceRecords RegExpReplaceAudit
open OperatorsAudit (coercion run_coercion)
open CallAudit (followed_assoc)
open SubstitutionAudit (str)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {initial r owner : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {obj fn id : ObjectId} {c : Cell}
    {h mid f : Heap} {recv arg v : Value} {s : JSString} {err : Abrupt} {args : List Value}
    {out : Outcome Value} {slots : RegExp.Slots} {i : Nat}
local notation "dispatch" => ecmaDispatch initial opts host policy

open PromiseAudit (Code)

def callableAt (h : Heap) (value : Value) (flag : Bool) : Prop :=
  match value with
  | .object fn => ∃ c, h.objects fn = some c ∧ c.callable = flag
  | _ => flag = false

theorem selected {k : Bool → Effect α} {o : Outcome α} :
    followed (slot Cell.callable v) k h f o ↔ ∃ flag, callableAt h v flag ∧ k flag h f o := by
  cases v <;> simp only [slot,callableAt,followed_success,exists_eq_left]
  rw [followed_assoc]
  simp only [followed_success]
  simp only [followed,objectSlot]
  grind

def invalidResult (v : Value) : Prop := v ≠ .null ∧ ∀ id, v ≠ .object id

def overrideResult : Value → Effect (Option ObjectId)
  | .null => success none
  | .object id => success (some id)
  | _ => ReferenceRecords.failure .typeError

theorem invalid :
    overrideResult v h f (.error err) ↔ invalidResult v ∧ f = h ∧ err = .fault .typeError := by
  cases v <;> simp [overrideResult,invalidResult,success,ReferenceRecords.failure]

/-- A dynamic exec can return an arbitrary object (including an object
with throwing accessors). No result property is read or coerced. -/
theorem override_ok {result : Option ObjectId} :
    followed (dispatchCall δ v (.object obj) [.string s]) overrideResult h f (.ok result) ↔
      Runs δ h (call v (.object obj) [.string s]) f
        (.ok ((result.map Value.object).getD .null)) := by
  rw [followed_ok,←run_call]
  unfold run
  constructor
  · rintro ⟨_,answer,called,ok⟩
    cases answer <;> simp only [overrideResult,ReferenceRecords.failure,success,reduceCtorEq,and_false,
      Except.ok.injEq] at ok <;> first | contradiction | (obtain ⟨rfl,rfl⟩ := ok;exact called)
  · intro called
    refine ⟨_,_,called,?_⟩
    cases result <;> exact ⟨rfl,rfl⟩

theorem override_error :
    followed (dispatchCall δ v (.object obj) [.string s]) overrideResult h f (.error err) ↔
      Runs δ h (call v (.object obj) [.string s]) f (.error err) ∨
      (∃ bad, Runs δ h (call v (.object obj) [.string s]) f (.ok bad) ∧ invalidResult bad ∧
        err = .fault .typeError) := by
  simp only [followed_error,←run_call,run,invalid]
  apply or_congr_right
  exact ⟨fun ⟨_,_,called,bad,rfl,eq⟩ => ⟨_,called,bad,eq⟩,
    fun ⟨_,called,bad,eq⟩ => ⟨_,_,called,bad,rfl,eq⟩⟩

/-- In the non-callable branch the receiver is tested in the post-getter
heap. There is no brand check at all on the callable branch. -/
def afterLookup (δ : Dispatch) (r : Realm) (obj : ObjectId) (s : JSString) (hook : Value) :
    Effect (Option ObjectId) := fun h f out =>
  (callableAt h hook true ∧
    followed (dispatchCall δ hook (.object obj) [.string s]) overrideResult h f out) ∨
  (callableAt h hook false ∧ ∃ c, h.objects obj = some c ∧
    (if c.regExpMatcher then intrinsic δ r obj s h f out
     else f = h ∧ out = .error (.fault .typeError)))

private theorem lookup_iff {hook : Value} {o : Outcome (Option ObjectId)} :
    followed (slot Cell.callable hook) (fun yes =>
      if yes then followed (dispatchCall δ hook (.object obj) [.string s]) overrideResult
      else followed (objectSlot obj) fun cell =>
        if cell.regExpMatcher then intrinsic δ r obj s else ReferenceRecords.failure .typeError)
      h f o ↔ afterLookup δ r obj s hook h f o := by
  rw [selected,afterLookup]
  constructor
  · rintro ⟨_|_,check,go⟩
    · rcases go with ⟨_,_,⟨_,found,rfl,eq⟩,next⟩|⟨_,⟨_,_,_,bad⟩,_⟩
      · cases eq
        refine .inr ⟨check,_,found,?_⟩
        split at next <;> simp_all only [↓reduceIte] <;> exact next
      · contradiction
    · exact .inl ⟨check,go⟩
  · rintro (⟨check,call⟩|⟨check,c,live,go⟩)
    · exact ⟨true,check,call⟩
    · refine ⟨false,check,.inl ⟨h,c,⟨c,live,rfl,rfl⟩,?_⟩⟩
      split at go <;> rename_i status <;> simp only [status,↓reduceIte] <;> exact go

theorem test_ok :
    effect δ r .test (.object obj) arg h f (.ok v) ↔
      ∃ mid s z hook result, str δ r arg h mid (.ok s) ∧
        readKey δ obj (key "exec") mid z (.ok hook) ∧
        afterLookup δ r obj s hook z f (.ok result) ∧ v = .boolean result.isSome := by
  rw [effect,after_ok]
  constructor
  · rintro ⟨_,_,_,conv,go,rfl⟩
    obtain ⟨_,_,get,tail⟩ := followed_ok.mp go
    exact ⟨_,_,_,_,_,conv,get,lookup_iff.mp tail,rfl⟩
  · rintro ⟨_,_,_,_,_,conv,get,tail,rfl⟩
    exact ⟨_,_,_,conv,.inl ⟨_,_,get,lookup_iff.mpr tail⟩,rfl⟩

theorem test_error :
    effect δ r .test (.object obj) arg h f (.error err) ↔
      str δ r arg h f (.error err) ∨
      ∃ mid s, str δ r arg h mid (.ok s) ∧
        (readKey δ obj (key "exec") mid f (.error err) ∨
         ∃ z hook, readKey δ obj (key "exec") mid z (.ok hook) ∧
           afterLookup δ r obj s hook z f (.error err)) := by
  rw [effect,after_error]
  apply or_congr_right
  apply exists_congr
  intro mid
  apply exists_congr
  intro s
  apply and_congr_right
  intro _
  rw [target,execute,followed_error]
  apply or_congr_right
  apply exists_congr
  intro z
  apply exists_congr
  intro hook
  exact and_congr_right fun _ => lookup_iff

end Ecma262.Runtime.RegExpExecAudit
