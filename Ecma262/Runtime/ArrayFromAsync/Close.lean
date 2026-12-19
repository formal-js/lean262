module

public import Ecma262.Runtime.ArrayFromAsync.Program

@[expose] public section

namespace Ecma262.Runtime.ArrayFromAsync
open SimpleAudit (before extend_suspension)
open Interfaces (prepareAwait await_then)
open ForOfAudit (inner returnCall run_inner)
open CollectionAbrupt (Published expose_error)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {δ : Dispatch} {r : Realm} {it : IteratorRecord} {h m z f : Heap}
  {i k : Nat} {fn : ObjectId} {v reason : Value} {p : Program Unit}

def close {α : Type} (r : Realm) (it : IteratorRecord) (reason : Value) : Program α :=
  asyncIteratorClose it r (.error (.thrown reason)) (await r)

/-- A throw survives a missing return method, a failed lookup, a failed
call or an abrupt Await preparation. Effects of the attempt survive too. -/
theorem close_now {out : Outcome α} :
    Runs δ h (close r it reason) f out ↔
      (∃ report, returnCall δ it (await r) h f report) ∧ out = .error (.thrown reason) := by
  change Runs δ h (Program.bind (inner r it (await r)).capture (fun report =>
    .endWith (IteratorRecord.closeDecision (.error (.thrown reason)) report))) _ _ ↔ _
  rw [ZipAudit.inspect_iff,←run_inner]
  constructor
  · rintro ⟨_,report,ran,last⟩
    cases last
    exact ⟨⟨_,ran⟩,rfl⟩
  · rintro ⟨⟨_,ran⟩,rfl⟩
    exact ⟨_,_,ran,.done⟩

/-- Return is really awaited, even on an existing throw. The resumed
continuation ignores both fulfillment (including a primitive) and
rejection, preserving exactly the original reason. -/
theorem close_waits (α : Type) (reason : Value)
    (found : Runs δ h (getMethod r (.object it.iterator) (key "return")) m (.ok (some fn)))
    (called : Runs δ m (call (.object fn) (.object it.iterator)) z (.ok v))
    (ready : Runs δ z (prepareAwait r v) f (.ok i)) :
    Suspends δ h (close (α := α) r it reason) f (.awaitAt i) (fun _ => .fail (.thrown reason)) := by
  have pause : Suspends δ h (inner r it (await r)) f (.awaitAt i) (fun ans =>
      Program.bind (.endWith ans) fun value => .done (some value)) := by
    apply before found
    apply before called
    exact await_then ready _
  let endClose := fun report => (Program.endWith (IteratorRecord.closeDecision
    (.error (.thrown reason)) report) : Program α)
  have wait := extend_suspension (pause_capture pause) endClose
  refine Eq.mp ?_ wait
  change Suspends _ _ _ _ _ _ = Suspends _ _ (Program.bind (inner r it (await r)).capture endClose) _ _ _
  congr 1
  funext ans
  cases ans <;> rfl

def guardWrite (r : Realm) (it : IteratorRecord) (k : Nat) (work : Program Unit) : Program Result := do
  ifAbruptCloseAsyncIterator it r (exposeThrow r work) (await r)
  return .inl (k+1)

theorem guard_ok (ok : Runs δ h p f (.ok ())) :
    Runs δ h (guardWrite r it k p) f (.ok (.inl (k+1))) := by
  unfold guardWrite ifAbruptCloseAsyncIterator
  simp only [Bind.bind,Program.bind_assoc]
  apply Runs.bind_normal (ok.expose_normal r).capture
  exact .done

theorem guard_pause {resume : Outcome Value → Program Unit}
    (wait : Suspends δ h p f (.awaitAt i) resume) :
    Suspends δ h (guardWrite r it k p) f (.awaitAt i)
      (fun ans => guardWrite r it k (resume ans)) :=
  extend_suspension (extend_suspension (pause_capture (extend_suspension
    (pause_capture wait) _)) _) _

/-- Failure of any one of Call, Await or Define reaches the same
AsyncIteratorClose boundary. The throw is materialized before GetMethod. -/
theorem guard_failed (failed : Runs δ h p m (.error raw))
    (pub : Published r m raw z (.thrown reason))
    (cleanup : ∃ report, returnCall δ it (await r) z f report) :
    Runs δ h (guardWrite r it k p) f (.error (.thrown reason)) := by
  have exposed : Runs δ h (exposeThrow r p) z (.error (.thrown reason)) :=
    expose_error.mpr ⟨_,_,failed,pub⟩
  have placed : Runs δ h (ifAbruptCloseAsyncIterator it r (exposeThrow r p) (await r))
      f (.error (.thrown reason)) := by
    apply Runs.bind_normal exposed.capture
    exact close_now.mpr ⟨cleanup,rfl⟩
  exact Runs.bind_abrupt placed

theorem guard_closing {b t : Heap} (failed : Runs δ h p m (.error raw))
    (pub : Published r m raw z (.thrown reason))
    (found : Runs δ z (getMethod r (.object it.iterator) (key "return")) b (.ok (some fn)))
    (called : Runs δ b (call (.object fn) (.object it.iterator)) t (.ok v))
    (ready : Runs δ t (prepareAwait r v) f (.ok i)) :
    Suspends δ h (guardWrite r it k p) f (.awaitAt i) (fun _ => .fail (.thrown reason)) := by
  have exposed : Runs δ h (exposeThrow r p) z (.error (.thrown reason)) :=
    expose_error.mpr ⟨_,_,failed,pub⟩
  unfold guardWrite ifAbruptCloseAsyncIterator
  simp only [Bind.bind,Program.bind_assoc]
  apply before exposed.capture
  exact extend_suspension (close_waits Unit reason found called ready)
    (fun _ => .done (.inl (k+1) : Result))

end Ecma262.Runtime.ArrayFromAsync
