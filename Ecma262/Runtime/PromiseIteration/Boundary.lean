module

public import Ecma262.Runtime.PromiseIteration.Setup

@[expose] public section

namespace Ecma262.Runtime.PromiseIteration
open ReferenceRecords
open AsyncFromSyncAudit (decline deliver)
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

variable {δ : Dispatch} {r : Realm} {h f : Heap} {ctor resolve : ObjectId}
    {kind : Combinator} {it : IteratorRecord} {cap : PromiseCapability} {items recv : Value}
    {v : Value} {e : Abrupt} {reply : Reply}

/-- Once there is a capability, a normal result is always its promise.
A throw escaping that phase must come from Reject itself. The last
alternative keeps the runtime's separate non-throw return signal
explicit instead of treating it as an exception value. -/
def Boundary (δ : Dispatch) (cap : PromiseCapability) (final : Heap) (out : Outcome Value) :=
  out = .ok (.object cap.promise) ∨
  (∃ h v e, dispatchCall δ (.object cap.reject) .undefined [v] h final (.error e) ∧
      out = .error e) ∨ ∃ v, out = .error (.returned v)

theorem deliver_boundary (act : deliver δ cap true v h f out) : Boundary δ cap f out := by
  rcases deliver_iff.mp act with ⟨_,_,ok⟩|⟨_,call,eq⟩
  · exact .inl ok
  · exact .inr (.inl ⟨_,_,_,call,eq⟩)

theorem decline_boundary (act : decline δ r cap e h f out) : Boundary δ cap f out := by
  cases e with
  | fault => obtain ⟨_,_,deliver⟩ := decline_fault.mp act; exact deliver_boundary deliver
  | thrown => rw [decline_throw] at act; exact deliver_boundary act
  | returned v =>
    rcases act with ⟨_,_,bad,_⟩|⟨_,signal,eq⟩
    · cases bad
    · cases signal; exact .inr (.inr ⟨_,eq⟩)

theorem close_failed (act : AsyncFromSyncAudit.close δ r it e h f (α := Value) out) :
    ∃ reason, out = .error reason := by
  cases e with
  | fault =>
    rcases act with ⟨_,_,_,body⟩|⟨_,_,err⟩
    · rw [ArrayFrom.run_close] at body; exact ArrayFrom.close_failed body
    · exact ⟨_,err⟩
  | _ =>
    simp only [AsyncFromSyncAudit.close,ArrayFrom.run_close] at act
    exact ArrayFrom.close_failed act

theorem finish_boundary (act : finish δ r cap (it,.error e) h f out) :
    Boundary δ cap f out := by
  rw [finish] at act
  split at act
  · exact decline_boundary act
  obtain ⟨_,_,close,rest⟩ := act
  obtain ⟨_,rfl⟩ := close_failed close
  exact decline_boundary rest

theorem begin_boundary (act : begin δ r kind ctor items cap h f out) :
    Boundary δ cap f out := by
  rcases begin_iff.mp act with
    ⟨_,_,_,declined⟩|⟨_,_,_,(⟨_,_,_,declined⟩|⟨_,_,_,⟨other,answer⟩,_,_,body,last⟩)⟩
  · exact decline_boundary declined
  · exact decline_boundary declined
  cases answer with
  | error => exact finish_boundary last
  | ok v =>
    obtain ⟨_,eq⟩ := perform_answer body
    subst v; exact .inl last.2

theorem returned (act : combined δ r kind recv items h f (.ok v)) :
    ∃ m ctor cap, recv = .object ctor ∧ PromiseAudit.capability δ r recv h m (.ok cap) ∧
      begin δ r kind ctor items cap m f (.ok v) ∧ v = .object cap.promise := by
  rcases separate_iff.mp act with ⟨_,_,bad⟩|⟨m,ctor,cap,eq,made,body⟩
  · cases bad
  rcases begin_boundary body with ok|⟨_,_,_,_,bad⟩|⟨_,bad⟩
  · exact ⟨_,_,_,eq,made,body,Except.ok.inj ok⟩
  · cases bad
  · cases bad

theorem raised (act : combined δ r kind recv items h f (.error e))
    (exception : ∀ v, e ≠ .returned v) :
    PromiseAudit.capability δ r recv h f (.error e) ∨
      ∃ m ctor cap a v, recv = .object ctor ∧ PromiseAudit.capability δ r recv h m (.ok cap) ∧
        begin δ r kind ctor items cap m f (.error e) ∧
        dispatchCall δ (.object cap.reject) .undefined [v] a f (.error e) := by
  rcases separate_iff.mp act with ⟨_,fail,eq⟩|⟨m,ctor,cap,eq,made,body⟩
  · cases eq; exact .inl fail
  rcases begin_boundary body with bad|⟨_,_,_,call,matchErr⟩|⟨v,bad⟩
  · cases bad
  · cases matchErr; exact .inr ⟨_,_,_,_,_,eq,made,body,call⟩
  · exact (exception v (Except.error.inj bad)).elim

end Ecma262.Runtime.PromiseIteration
