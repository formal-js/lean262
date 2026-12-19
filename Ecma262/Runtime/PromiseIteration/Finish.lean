module

public import Ecma262.Runtime.PromiseIteration.Loop

@[expose] public section

namespace Ecma262.Runtime.PromiseIteration
open ReferenceRecords
open ArgumentAudit (inspect run_inspect)
open AsyncFromSyncAudit (check run_check deliver decline)
open ArrayFrom (close_throw run_close)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {r : Realm} {it : IteratorRecord} {h f : Heap}
  {cap : PromiseCapability} {reply : Reply} {e : Abrupt} {fault : Fault} {value : Value}

/-- IteratorClose can call user code. A locally raised exception therefore
gets its identity before return is fetched. -/
theorem close_pending :
    run δ (withIteratorCompletion r (.error e : Outcome Value) (it.close r)) =
      AsyncFromSyncAudit.close δ r it e := by
  cases e <;> first | rfl | simp only [withIteratorCompletion,AsyncFromSyncAudit.close,
    Bind.bind,run_bind,run_alloc]; rfl

def finish (δ : Dispatch) (r : Realm) (cap : PromiseCapability) : Reply → Effect Value
  | (_, .ok v) => success v
  | (it, .error e) =>
    if it.done then decline δ r cap e
    else inspect (AsyncFromSyncAudit.close δ r it e) fun pending => check δ r cap pending success

theorem run_finish :
    run δ (finishPromiseCombination r cap reply) = finish δ r cap reply := by
  obtain ⟨it,e|v⟩ := reply
  · cases done : it.done
    · simp only [finishPromiseCombination,finish,done,Bool.false_eq_true,ite_false,Bind.bind,
        run_inspect,close_pending,run_check,run_done]
    · simp only [finishPromiseCombination,finish,done,ite_true,Bind.bind,pure,run_bind,run_done,
        followed_success,run_check,check]
  · exact run_done _

/-- Reject is called once with the capability as source of the function,
undefined as receiver and exactly one argument. Its own error, if any,
propagates rather than entering this path again. -/
theorem deliver_iff : deliver δ cap true value h f out ↔
    (∃ answer, dispatchCall δ (.object cap.reject) .undefined [value] h f (.ok answer) ∧
      out = .ok (.object cap.promise)) ∨
    ∃ bad, dispatchCall δ (.object cap.reject) .undefined [value] h f (.error bad) ∧
      out = .error bad := by
  unfold deliver followed
  apply or_congr_left
  constructor
  · rintro ⟨_,_,act,rfl,eq⟩; exact ⟨_,act,eq⟩
  · rintro ⟨_,act,eq⟩; exact ⟨_,_,act,rfl,eq⟩

theorem decline_throw :
    decline δ r cap (.thrown value) = deliver δ cap true value := by
  simp only [decline,thrownValue,pure,run_done,followed_success]

theorem decline_fault : decline δ r cap (.fault fault) h f out ↔
    ∃ o, h.objects o = none ∧ deliver δ cap true (.object o)
      (h.set o (errorCell (r.errorProto (.native fault)))) f out := by
  simp only [decline,thrownValue,pure,Bind.bind,run_bind,run_alloc,run_done,
    OperatorsAudit.followed_assoc,followed_success]
  constructor
  · rintro (⟨_,_,⟨_,free,rfl,eq⟩,act⟩|⟨_,⟨_,_,_,eq⟩,_⟩)
    · cases eq; exact ⟨_,free,act⟩
    · cases eq
  · rintro ⟨o,free,act⟩; exact .inl ⟨_,o,⟨o,free,rfl,rfl⟩,act⟩

theorem on_throw (active : it.done = false) :
    finish δ r cap (it,.error (.thrown value)) h f out ↔
      ∃ after cleanup, Runs δ h (ZipAudit.closing r it) after cleanup ∧
        deliver δ cap true value after f out := by
  rw [finish,ite_eq_right (by simp [active]),AsyncFromSyncAudit.close,run_close]
  case x_1 => simp
  constructor
  · rintro ⟨_,_,act,next⟩
    obtain ⟨⟨_,close⟩,rfl⟩ := close_throw.mp act
    exact ⟨_,_,close,decline_throw ▸ (show decline δ r cap (.thrown value) _ _ _ from next)⟩
  · rintro ⟨_,_,close,act⟩
    exact ⟨_,_,close_throw.mpr ⟨⟨_,close⟩,rfl⟩,by simp only [check,decline_throw]; exact act⟩

/-- No restriction on the result of return. Even an abrupt cleanup
retains all its effects and cannot replace the fresh rejection reason. -/
theorem on_fault (active : it.done = false) :
    finish δ r cap (it,.error (.fault fault)) h f out ↔
      ∃ o after cleanup, h.objects o = none ∧
        Runs δ (h.set o (errorCell (r.errorProto (.native fault))))
          (ZipAudit.closing r it) after cleanup ∧
        deliver δ cap true (.object o) after f out := by
  rw [finish,ite_eq_right (by simp [active]),AsyncFromSyncAudit.close,ArgumentAudit.inspect_followed]
  constructor
  · rintro ⟨_,_,⟨o,free,rfl,eq⟩,next⟩
    cases eq
    have tail : finish δ r cap (it,.error (.thrown (.object o)))
        (h.set o (errorCell (r.errorProto (.native fault)))) f out := by
      rw [finish,ite_eq_right (by simp [active])]; exact next
    obtain ⟨_,_,close,reject⟩ := (on_throw active).mp tail
    exact ⟨o,_,_,free,close,reject⟩
  · rintro ⟨o,_,_,free,close,reject⟩
    refine ⟨_,.ok o,⟨o,free,rfl,rfl⟩,?_⟩
    have tail := (on_throw (value := .object o) (cap := cap) active).mpr ⟨_,_,close,reject⟩
    rw [finish,ite_eq_right (by simp [active])] at tail
    exact tail

theorem already_done :
    finish δ r cap (it.finish,.error e) = decline δ r cap e := by
  rw [finish,ite_eq_left (show it.finish.done = true by rfl)]

end Ecma262.Runtime.PromiseIteration
