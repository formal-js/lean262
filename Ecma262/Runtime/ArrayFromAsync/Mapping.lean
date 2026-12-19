module

public import Ecma262.Runtime.ArrayFromAsync.Iterator

@[expose] public section

namespace Ecma262.Runtime.ArrayFromAsync
open ReferenceRecords
open SimpleAudit (before extend_suspension)
open Interfaces (prepareAwait await_then)
open CollectionAbrupt (Published)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r : Realm} {δ : Dispatch} {dest input : ObjectId} {it : IteratorRecord}
  {mapper recv v x pending reason : Value} {h m z t f : Heap}
  {k i n : Nat} {prop : Key} {rest : List Nat}

def defineAfter (dest : ObjectId) (prop : Key) (ans : Outcome Value) : Program Unit :=
  Program.bind (.endWith ans) (createDataPropertyOrThrow dest prop)

/-- An unmapped async iterator value goes directly to Define. A value
which is itself a promise is not separately awaited here. -/
theorem direct :
    run δ (writeValue r dest .undefined recv k prop x) = ArrayFrom.define δ dest prop x :=
  ArrayFrom.run_define

theorem mapping (enabled : mapper ≠ .undefined) :
    writeValue r dest mapper recv k prop x =
      Program.bind (call mapper recv [x,.number (Number.ofInt k)]) fun value =>
        Program.bind (await r value) (createDataPropertyOrThrow dest prop) := by
  simp only [writeValue,asyncMapper,enabled,ite_false,Bind.bind,Program.bind_assoc]

/-- With mapping enabled no synchronous completion of a successful write
is possible. Call and Await preparation are the two pre-suspension errors. -/
theorem mapped_now (enabled : mapper ≠ .undefined) :
    Runs δ h (writeValue r dest mapper recv k prop x) f out ↔
      ∃ e, out = .error e ∧
        (dispatchCall δ mapper recv [x,.number (Number.ofInt k)] h f (.error e) ∨
          ∃ z pending, dispatchCall δ mapper recv [x,.number (Number.ofInt k)] h z (.ok pending) ∧
            Runs δ z (prepareAwait r pending) f (.error e)) := by
  rw [mapping enabled,Conventions.question_iff,←run_call]
  constructor
  · rintro (⟨_,_,called,rest⟩|⟨_,failed,eq⟩)
    · rcases Conventions.question_iff.mp rest with ⟨_,_,bad,_⟩|⟨_,bad,eq⟩
      · exact (no_normal_await _ bad).elim
      obtain ⟨_,prep,err⟩ := SimpleAudit.await_run.mp bad
      cases err
      exact ⟨_,eq,.inr ⟨_,_,called,prep⟩⟩
    · exact ⟨_,eq,.inl failed⟩
  · rintro ⟨_,rfl,failed|⟨_,_,called,prep⟩⟩
    · exact .inr ⟨_,failed,rfl⟩
    · exact .inl ⟨_,_,called,Runs.bind_abrupt (SimpleAudit.await_run.mpr ⟨_,prep,rfl⟩)⟩

theorem map_wait (enabled : mapper ≠ .undefined)
    (called : dispatchCall δ mapper recv [x,.number (Number.ofInt k)] h z (.ok pending))
    (ready : Runs δ z (prepareAwait r pending) f (.ok i)) :
    Suspends δ h (writeValue r dest mapper recv k prop x) f (.awaitAt i) (defineAfter dest prop) := by
  rw [mapping enabled]
  rw [←run_call] at called
  exact before called (await_then ready _)

def afterMap (r : Realm) (dest : ObjectId) (it : IteratorRecord) (mapper recv : Value)
    (k : Nat) (prop : Key) (ans : Outcome Value) : Program Value :=
  carry r dest it mapper recv (guardWrite r it k (defineAfter dest prop ans))

theorem iterator_maps (enabled : mapper ≠ .undefined)
    (got : ForOfAudit.consume δ r v h m (.ok (some x)))
    (called : dispatchCall δ mapper recv [x,.number (Number.ofInt k)] m z (.ok pending))
    (ready : Runs δ z (prepareAwait r pending) f (.ok i)) :
    Suspends δ h (afterNext r dest it mapper recv k prop (.ok v)) f (.awaitAt i)
      (afterMap r dest it mapper recv k prop) :=
  item_waits got (guard_pause (map_wait enabled called ready))

theorem define_after :
    run δ (defineAfter dest prop (.ok x)) = ArrayFrom.define δ dest prop x :=
  ArrayFrom.run_define

theorem reject_after :
    defineAfter dest prop (.error (.thrown reason)) = .fail (.thrown reason) := rfl

theorem map_failure (enabled : mapper ≠ .undefined)
    (got : ForOfAudit.consume δ r v h m (.ok (some x)))
    (bad : dispatchCall δ mapper recv [x,.number (Number.ofInt k)] m z (.error raw) ∨
      ∃ b pending, dispatchCall δ mapper recv [x,.number (Number.ofInt k)] m b (.ok pending) ∧
        Runs δ b (prepareAwait r pending) z (.error raw))
    (pub : Published r z raw t (.thrown reason))
    (cleanup : ∃ report, ForOfAudit.returnCall δ it (await r) t f report) :
    Runs δ h (afterNext r dest it mapper recv k prop (.ok v)) f (.error (.thrown reason)) :=
  carry_error (item got (guard_failed ((mapped_now enabled).mpr ⟨_,rfl,bad⟩) pub cleanup))

theorem rejected_map (cleanup : ∃ report, ForOfAudit.returnCall δ it (await r) h f report) :
    Runs δ h (afterMap r dest it mapper recv k prop (.error (.thrown reason))) f
      (.error (.thrown reason)) :=
  carry_error (guard_failed (m := h) (raw := .thrown reason) .done ⟨rfl,rfl⟩ cleanup)

/-- The mapper rejection is pending throughout the return-method Await.
After it resumes the rejection wins even over another rejection. -/
theorem rejected_map_waits
    (found : Runs δ h (getMethod r (.object it.iterator) (key "return")) m (.ok (some fn)))
    (called : Runs δ m (call (.object fn) (.object it.iterator)) z (.ok v))
    (ready : Runs δ z (prepareAwait r v) f (.ok i)) :
    Suspends δ h (afterMap r dest it mapper recv k prop (.error (.thrown reason))) f
      (.awaitAt i) (fun _ => .fail (.thrown reason)) := by
  have pause := guard_closing (p := defineAfter dest prop (.error (.thrown reason)))
    (k := k) (h := h) (m := h) (reason := reason) (raw := .thrown reason)
    .done ⟨rfl,rfl⟩ found called ready
  exact carry_pause pause

theorem failed_define (bad : ArrayFrom.define δ dest prop x h z (.error raw))
    (pub : Published r z raw t (.thrown reason))
    (cleanup : ∃ report, ForOfAudit.returnCall δ it (await r) t f report) :
    Runs δ h (afterMap r dest it mapper recv k prop (.ok x)) f (.error (.thrown reason)) := by
  rw [←define_after] at bad
  exact carry_error (guard_failed bad pub cleanup)

theorem mapped_more {resume : Outcome Value → Program Value}
    (written : ArrayFrom.define δ dest prop x h m (.ok ()))
    (more : Suspends δ m (cursor r dest it mapper recv (k+1)) f (.awaitAt i) resume) :
    Suspends δ h (afterMap r dest it mapper recv k prop (.ok x)) f (.awaitAt i) resume := by
  rw [←define_after] at written
  exact carry_more (guard_ok written) more

theorem unmapped_more {resume : Outcome Value → Program Value}
    (got : ForOfAudit.consume δ r v h m (.ok (some x)))
    (written : ArrayFrom.define δ dest prop x m z (.ok ()))
    (more : Suspends δ z (cursor r dest it .undefined recv (k+1)) f (.awaitAt i) resume) :
    Suspends δ h (afterNext r dest it .undefined recv k prop (.ok v)) f (.awaitAt i) resume := by
  rw [←direct (r := r) (recv := recv) (k := k)] at written
  exact carry_more (item got (guard_ok written)) more

end Ecma262.Runtime.ArrayFromAsync
