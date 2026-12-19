module

public import Ecma262.Runtime.ArrayFromAsync.Close

@[expose] public section

namespace Ecma262.Runtime.ArrayFromAsync
open SimpleAudit (before extend_suspension)
open Interfaces (prepareAwait await_then consumeResult)
open ReferenceRecords
open ArrayFrom (run_finish run_define)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r : Realm} {dest : ObjectId} {it : IteratorRecord}
  {k i : Nat} {prop : Key} {mapper recv v pending reason : Value} {h m z f : Heap}
  {next : Outcome Value → Program Result} {p : Program Result}

/-- The continuation saved by a suspension inside the repeat loop. -/
def carry (r : Realm) (dest : ObjectId) (it : IteratorRecord) (mapper recv : Value)
    (p : Program Result) : Program Value :=
  resumeLoop p (iteration r dest it mapper recv) .endWith

theorem carry_pause (wait : Suspends δ h p f (.awaitAt i) next) :
    Suspends δ h (carry r dest it mapper recv p) f (.awaitAt i)
      (fun ans => carry r dest it mapper recv (next ans)) :=
  extend_suspension (pause_capture wait) _

theorem carry_done (ok : Runs δ h p f (.ok (.inr v))) :
    Runs δ h (carry r dest it mapper recv p) f (.ok v) := by
  apply Runs.bind_normal ok.capture
  exact .done

theorem carry_error (bad : Runs δ h p f (.error e)) :
    Runs δ h (carry r dest it mapper recv p) f (.error e) := by
  apply Runs.bind_normal bad.capture
  exact .done

theorem carry_more {resume : Outcome Value → Program Value}
    (ok : Runs δ h p m (.ok (.inl k)))
    (rest : Suspends δ m (cursor r dest it mapper recv k) f (.awaitAt i) resume) :
    Suspends δ h (carry r dest it mapper recv p) f (.awaitAt i) resume := by
  apply before ok.capture
  exact rest

def afterNext (r : Realm) (dest : ObjectId) (it : IteratorRecord) (mapper recv : Value)
    (k : Nat) (prop : Key) (ans : Outcome Value) : Program Value :=
  carry r dest it mapper recv
    (Program.bind (.endWith ans) (consume r dest it mapper recv k prop))

theorem format {d : Dispatch} (safe : k < 2^53) (spell : Index.Spelling prop k) (r : Realm) :
    Runs d h (indexKey k) h (.ok prop) := by
  change run d _ _ _ _
  rw [RegExpReplaceAudit.run_decimal safe r.options.roundUp]
  exact ⟨rfl,_,rfl,spell⟩

/-- First suspend *after* calling next. No done/value getter and no
mapping occurs until resumption, even for an already fulfilled promise. -/
theorem next_await (safe : k < 2^53-1) (spell : Index.Spelling prop k)
    (called : dispatchCall δ it.nextMethod (.object it.iterator) [] h m (.ok pending))
    (ready : Runs δ m (prepareAwait r pending) f (.ok i)) :
    Suspends δ h (cursor r dest it mapper recv k) f (.awaitAt i)
      (afterNext r dest it mapper recv k prop) := by
  apply Suspends.inLoop
  unfold iteration
  rw [ite_eq_right (Nat.not_le.mpr safe)]
  apply before (format (by omega) spell r)
  rw [←run_call] at called
  apply before called
  exact await_then ready _

theorem next_error (safe : k < 2^53-1) (spell : Index.Spelling prop k)
    (bad : dispatchCall δ it.nextMethod (.object it.iterator) [] h f (.error err) ∨
      ∃ m v, dispatchCall δ it.nextMethod (.object it.iterator) [] h m (.ok v) ∧
        Runs δ m (prepareAwait r v) f (.error err)) :
    Runs δ h (cursor r dest it mapper recv k) f (.error err) := by
  apply Runs.loop (response := .error err) _ .done
  apply Repeats.abrupt
  unfold iteration
  rw [ite_eq_right (Nat.not_le.mpr safe)]
  apply Runs.bind_normal (format (by omega) spell r)
  rcases bad with call|⟨_,_,call,fail⟩
  · rw [←run_call] at call
    exact Runs.bind_abrupt call
  rw [←run_call] at call
  apply Runs.bind_normal call
  exact Runs.bind_abrupt (SimpleAudit.await_run.mpr ⟨_,fail,rfl⟩)

theorem rejected_next :
    afterNext r dest it mapper recv k prop (.error (.thrown reason)) =
      .fail (.thrown reason) := rfl

theorem nonobject (bad : ∀ obj, v ≠ .object obj) :
    afterNext r dest it mapper recv k prop (.ok v) = .raise .typeError := by
  cases v <;> first | rfl | exact False.elim (bad _ rfl)

def processItem (r : Realm) (dest : ObjectId) (it : IteratorRecord) (mapper recv : Value)
    (k : Nat) (prop : Key) : Option Value → Program Result
  | none => (finish dest k).bind fun _ => .done (.inr (.object dest))
  | some item => record r dest it mapper recv k prop item

theorem consume_code :
    consume r dest it mapper recv k prop v =
    Program.bind (consumeResult r v) (processItem r dest it mapper recv k prop) := by
  simp only [consume,consumeResult,Bind.bind,Program.bind_assoc]
  apply congrArg (Program.bind _)
  funext obj
  apply congrArg (Program.bind _)
  funext done
  cases done
  · simp only [Bool.false_eq_true,ite_false,Program.bind_assoc]; rfl
  · simp only [ite_true,pure,Program.done,Program.bind,processItem,finish,Bind.bind,Program.bind_assoc]

theorem consume_error (bad : ForOfAudit.consume δ r v h f (.error e)) :
    Runs δ h (afterNext r dest it mapper recv k prop (.ok v)) f (.error e) := by
  rw [←ForOfAudit.run_consume] at bad
  apply carry_error
  change Runs δ h (consume _ _ _ _ _ _ _ _) _ _
  rw [consume_code]
  exact Runs.bind_abrupt bad

/-- Done means length Set and return, or propagation of a failed Set
without closing an exhausted iterator. -/
theorem consume_done (done : ForOfAudit.consume δ r v h m (.ok none))
    (set : ArrayFrom.finish δ dest k m f out) :
    Runs δ h (afterNext r dest it mapper recv k prop (.ok v)) f out := by
  rw [←ForOfAudit.run_consume] at done
  have ending : Runs δ m (finish dest k) f out := by
    change run δ _ _ _ _
    exact run_finish ▸ set
  have only : out = .ok (.object dest) ∨ ∃ err, out = .error err := by
    rcases set with ⟨_,yes,_,rest⟩|⟨_,_,eq⟩
    · cases yes
      · exact .inr ⟨_,rest.2⟩
      · exact .inl rest.2
    · exact .inr ⟨_,eq⟩
  rcases only with rfl|⟨_,rfl⟩
  · apply carry_done
    change Runs δ h (consume _ _ _ _ _ _ _ _) _ _
    rw [consume_code]
    apply Runs.bind_normal done
    exact Runs.bind_normal ending .done
  · apply carry_error
    change Runs δ h (consume _ _ _ _ _ _ _ _) _ _
    rw [consume_code]
    apply Runs.bind_normal done
    exact Runs.bind_abrupt ending

theorem item (got : ForOfAudit.consume δ r v h m (.ok (some x)))
    (ran : Runs δ m (guardWrite r it k (writeValue r dest mapper recv k prop x)) f out) :
    Runs δ h (consume r dest it mapper recv k prop v) f out := by
  rw [←ForOfAudit.run_consume] at got
  rw [consume_code]
  exact Runs.bind_normal got ran

theorem item_waits (got : ForOfAudit.consume δ r v h m (.ok (some x)))
    (wait : Suspends δ m (guardWrite r it k (writeValue r dest mapper recv k prop x))
      f (.awaitAt i) next) :
    Suspends δ h (afterNext r dest it mapper recv k prop (.ok v)) f (.awaitAt i)
      (fun ans => carry r dest it mapper recv (next ans)) := by
  rw [←ForOfAudit.run_consume] at got
  apply carry_pause
  change Suspends δ h (consume _ _ _ _ _ _ _ _) _ _ _
  rw [consume_code]
  exact before got wait

/-- The safe integer guard is tested before formatting and before next.
Its TypeError is already allocated by the time return is looked up. -/
theorem overflow (large : 2^53-1 ≤ k) (fresh : h.objects err = none)
    (cleanup : ∃ report, ForOfAudit.returnCall δ it (await r)
      (h.set err (errorCell (r.errorProto (.native .typeError)))) f report) :
    Runs δ h (cursor r dest it mapper recv k) f (.error (.thrown (.object err))) := by
  apply Runs.loop (response := .error (.thrown (.object err))) _ .done
  apply Repeats.abrupt
  unfold iteration
  rw [ite_eq_left large]
  refine .step (.alloc fresh) ?_
  exact close_now.mpr ⟨cleanup,rfl⟩

theorem overflow_waits (large : 2^53-1 ≤ k) (fresh : h.objects err = none)
    (found : Runs δ (h.set err (errorCell (r.errorProto (.native .typeError))))
      (getMethod r (.object it.iterator) (key "return")) m (.ok (some fn)))
    (called : Runs δ m (call (.object fn) (.object it.iterator)) z (.ok v))
    (ready : Runs δ z (prepareAwait r v) f (.ok i)) :
    Suspends δ h (cursor r dest it mapper recv k) f (.awaitAt i)
      (fun _ => .fail (.thrown (.object err))) := by
  have paused : Suspends δ h (iteration r dest it mapper recv k) f (.awaitAt i)
      (fun _ => .fail (.thrown (.object err))) := by
    unfold iteration
    rw [ite_eq_left large]
    refine .step (.alloc fresh) ?_
    exact close_waits Result (.object err) found called ready
  exact Suspends.inLoop paused

end Ecma262.Runtime.ArrayFromAsync
