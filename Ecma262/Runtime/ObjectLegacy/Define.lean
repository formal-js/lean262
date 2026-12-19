module

public import Ecma262.Runtime.ReflectAuditEffects
public import Ecma262.Runtime.ObjectIntegrity.Ordinary

@[expose] public section

namespace Ecma262.Runtime.ObjectLegacy
open ReferenceRecords OperatorsAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {δ : Dispatch} {r : Realm} {getter : Bool} {h z : Heap}
  {v name fn : Value} {o f : ObjectId} {k : Key} {e : Abrupt}

/-- The other accessor field is absent, so a configurable existing
accessor keeps that field. A newly created one defaults it to undefined. -/
def descriptor (getter : Bool) (f : ObjectId) : Descriptor :=
  ⟨if getter then .accessor (some (some f)) none
   else .accessor none (some (some f)),some true,some true⟩

def callable : Value → Effect ObjectId
  | .object f => followed (objectSlot f) fun c =>
      if c.callable then success f else failure .typeError
  | _ => failure .typeError

def define (δ : Dispatch) (r : Realm) (getter : Bool) (v name fn : Value) : Effect Value :=
  followed (objectFor r v) fun o =>
  followed (callable fn) fun f =>
  followed (convert δ r name) fun k =>
  followed (ArrayMoves.update δ o (.defineOwn k (descriptor getter f))) fun _ =>
    success .undefined

theorem run_define :
    run δ (ObjectProto.legacyDefine r getter v name fn) = define δ r getter v name fn := by
  simp only [ObjectProto.legacyDefine,define,Bind.bind,pure,run_bind,run_object,run_callable,
    run_if,ReflectAudit.key_step,definePropertyOrThrow,ArrayMoves.check_eq,
    run_done,run_raise]
  congr 1
  funext o
  cases fn <;>
    simp only [slot,callable,followed_assoc,followed_success,followed_failure,
      Bool.false_eq_true,ite_false]
  all_goals first | rfl | skip
  congr 1
  funext c
  cases c.callable <;>
    simp only [ite_true,Bool.false_eq_true,ite_false,followed_success,followed_failure,requireObject,run_done]
  all_goals rfl

theorem callable_ok :
    callable fn h z (.ok f) ↔
      z = h ∧ fn = .object f ∧ ∃ c, h.objects f = some c ∧ c.callable = true := by
  cases fn <;> simp [callable,ReferenceRecords.failure]
  rw [followed_ok]
  constructor
  · rintro ⟨_,_,⟨_,seen,rfl,eq⟩,rest⟩
    cases eq
    split at rest
    · obtain ⟨rfl,eq⟩ := rest; cases eq; exact ⟨rfl,rfl,_,seen,by assumption⟩
    · cases rest.2
  · rintro ⟨rfl,rfl,c,seen,yes⟩
    exact ⟨_,_,⟨_,seen,rfl,rfl⟩,by rw [yes]; exact ⟨rfl,rfl⟩⟩

theorem callable_error :
    callable fn h z (.error e) ↔ z = h ∧ e = .fault .typeError ∧ slot Cell.callable fn h h (.ok false) := by
  cases fn <;> simp [callable,slot,ReferenceRecords.failure,success]
  rw [followed_error,followed_ok]
  constructor
  · rintro (⟨_,_,_,eq⟩|⟨_,c,⟨_,seen,rfl,eq⟩,rest⟩)
    · contradiction
    cases eq
    cases yes : c.callable
    · simp only [yes,Bool.false_eq_true,ite_false] at rest
      obtain ⟨rfl,eq⟩ := rest
      exact ⟨rfl,Except.error.inj eq,_,_,⟨_,seen,rfl,rfl⟩,rfl,by rw [yes]⟩
    · simp only [yes,ite_true] at rest; cases rest.2
  · rintro ⟨rfl,rfl,_,c,⟨_,seen,rfl,eq⟩,_,no⟩
    cases eq
    exact .inr ⟨_,_,⟨_,seen,rfl,rfl⟩,by rw [← Except.ok.inj no]; exact ⟨rfl,rfl⟩⟩

theorem define_normal :
    define δ r getter v name fn h z (.ok answer) ↔ answer = .undefined ∧
      ∃ a o f c b k, objectFor r v h a (.ok o) ∧ fn = .object f ∧
        a.objects f = some c ∧ c.callable = true ∧ convert δ r name a b (.ok k) ∧
        method δ o (.defineOwn k (descriptor getter f)) b z (.ok true) := by
  simp only [define,followed_ok,callable_ok]
  constructor
  · rintro ⟨_,o,box,_,f,⟨rfl,rfl,c,seen,yes⟩,_,k,key,_,⟨⟩,write,rfl,eq⟩
    exact ⟨Except.ok.inj eq,_,_,_,_,_,_,box,rfl,seen,yes,key,ArrayMoves.update_ok.mp write⟩
  · rintro ⟨rfl,_,o,f,c,_,k,box,rfl,seen,yes,key,write⟩
    exact ⟨_,_,box,_,_,⟨rfl,rfl,_,seen,yes⟩,_,_,key,_,_,ArrayMoves.update_ok.mpr write,rfl,rfl⟩

theorem define_error :
    define δ r getter v name fn h z (.error e) ↔
      objectFor r v h z (.error e) ∨ ∃ a o, objectFor r v h a (.ok o) ∧
      ((z = a ∧ e = .fault .typeError ∧ slot Cell.callable fn a a (.ok false)) ∨
       ∃ f c, fn = .object f ∧ a.objects f = some c ∧ c.callable = true ∧
       (convert δ r name a z (.error e) ∨
        ∃ b k, convert δ r name a b (.ok k) ∧
         (method δ o (.defineOwn k (descriptor getter f)) b z (.error e) ∨
          method δ o (.defineOwn k (descriptor getter f)) b z (.ok false) ∧ e = .fault .typeError))) := by
  simp only [define,followed_error,callable_ok,callable_error,ArrayMoves.update_error,
    success,reduceCtorEq,and_false,exists_false,or_false]
  apply or_congr_right
  apply exists_congr; intro a
  apply exists_congr; intro o
  apply and_congr_right; intro _
  apply or_congr_right
  constructor
  · rintro ⟨_,f,⟨rfl,rfl,c,seen,yes⟩,failure⟩
    exact ⟨_,_,rfl,seen,yes,failure⟩
  · rintro ⟨f,c,rfl,seen,yes,failure⟩
    exact ⟨_,_,⟨rfl,rfl,_,seen,yes⟩,failure⟩

end Ecma262.Runtime.ObjectLegacy
