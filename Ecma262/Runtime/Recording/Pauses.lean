module

public import Ecma262.Runtime.Recording

@[expose] public section

namespace Ecma262.Runtime.Recording
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

universe u
variable {Event : Type u} {emit : Emitter Event} {δ : Dispatch} {h f : Heap}
  {α : Type} {p : Program α} {point : SuspensionPoint} {resume : Outcome Value → Program α}
  {log : List Event}

theorem record_iterations (emit : Emitter Event) (run : Runtime.Repeats δ h s body f out) :
    ∃ log, Repeats @emit δ h s body f out log := by
  obtain ⟨_,steps⟩ := record @emit (Runtime.Runs.loop (k := Program.endWith) run .done)
  cases steps with
  | loop iterations tail => cases tail; exact ⟨_,iterations⟩

theorem record_async (emit : Emitter Event) (run : Runtime.AsyncRun δ h ctx cap task f) :
    ∃ log, AsyncRun @emit δ h ctx cap task f log := by
  obtain ⟨_,steps⟩ := record @emit (Runtime.Runs.startAsync (k := Program.endWith) run .done)
  cases steps with
  | startAsync work tail => cases tail; exact ⟨_,work⟩

/-- Prefixes suspended in a loop or a nested asynchronous computation
have recordings even when no completion is derivable. -/
theorem record_pause (emit : Emitter Event) (pause : Runtime.Suspends δ h p f point resume) :
    ∃ log, Suspends @emit δ h p f point resume log := by
  induction pause using Runtime.Suspends.rec
    (motive_1 := fun {_} _ _ _ _ _ => True)
    (motive_2 := fun {_ _} _ _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ _ => True)
    (motive_5 := fun {_} _ _ _ _ _ => True)
  all_goals try exact True.intro
  case here => exact ⟨_,.here⟩
  case yielded => exact ⟨_,.yielded⟩
  case saveGenerator fresh _ => intro ih; exact ⟨_,.saveGenerator fresh ih.choose_spec⟩
  case step cmd _ _ => intro ih; exact ⟨_,.step (record_command @emit cmd).choose_spec ih.choose_spec⟩
  case nested work _ _ ih => exact ⟨_,.nested (record_async @emit work).choose_spec ih.choose_spec⟩
  case afterLoop run _ _ ih => exact ⟨_,.afterLoop (record_iterations @emit run).choose_spec ih.choose_spec⟩
  case inLoop _ ih => exact ⟨_,.inLoop ih.choose_spec⟩
  case nextIteration run _ _ ih => exact ⟨_,.nextIteration (record @emit run).choose_spec ih.choose_spec⟩

theorem Repeats.erase (run : Repeats @emit δ h s body f out log) :
    Runtime.Repeats δ h s body f out := by
  have full := (Runs.loop (k := Program.endWith) run .done).erase
  cases full with
  | loop iterations tail => cases tail; exact iterations

theorem AsyncRun.erase (run : AsyncRun @emit δ h ctx cap task f log) :
    Runtime.AsyncRun δ h ctx cap task f := by
  have full := (Runs.startAsync (k := Program.endWith) run .done).erase
  cases full with
  | startAsync work tail => cases tail; exact work

theorem Suspends.erase (pause : Suspends @emit δ h p f point resume log) :
    Runtime.Suspends δ h p f point resume := by
  induction pause using Suspends.rec
    (motive_1 := fun {_} _ _ _ _ _ _ => True)
    (motive_2 := fun {_ _} _ _ _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ _ _ => True)
    (motive_5 := fun {_} _ _ _ _ _ _ => True)
  all_goals try exact True.intro
  case here => exact .here
  case yielded => exact .yielded
  case saveGenerator fresh _ => exact Runtime.Suspends.saveGenerator fresh
  case step cmd _ _ => exact Runtime.Suspends.step cmd.erase
  case nested work _ _ ih => exact .nested work.erase ih
  case afterLoop run _ _ ih => exact .afterLoop run.erase ih
  case inLoop _ ih => exact .inLoop ih
  case nextIteration run _ _ ih => exact .nextIteration run.erase ih

theorem pause_iff (emit : Emitter Event) :
    Runtime.Suspends δ h p f point resume ↔ ∃ log, Suspends @emit δ h p f point resume log :=
  ⟨record_pause @emit,fun ⟨_,r⟩ => r.erase⟩

end Ecma262.Runtime.Recording
