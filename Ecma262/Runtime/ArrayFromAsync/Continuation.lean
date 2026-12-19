module

public import Ecma262.Runtime.ArrayAsync
public import Ecma262.Runtime.ArrayPublic.Receiver
public import Ecma262.Runtime.SimpleAudit.Effects
public import Ecma262.Runtime.ForOfAudit.Iterator
public import Ecma262.Runtime.StackConstructors.Async

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrayFromAsync
open SimpleAudit (before extend_suspension)
open Interfaces (prepareAwait await_then split_await)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {r : Realm} {h m f : Heap} {i : Nat}
  {point : SuspensionPoint} {next : Outcome Value → Program α} {p : Program α}

private theorem through_loop (part : Program (σ ⊕ β)) (body : σ → Program (σ ⊕ β))
    (k : Outcome β → Program α) :
    (resumeLoop part body k).capture = resumeLoop part body (fun x => (k x).capture) := by
  simp only [resumeLoop,Bind.bind,Ecma262.Runtime.Program.capture_bind]
  congr 1
  funext x
  rcases x with _|(_|_) <;> rfl

/-- Capturing a completion does not cross an Await, even when the awaited
operation is part of a repeat loop. The saved continuation still has the
same completion handler. -/
theorem pause_capture (paused : Suspends δ h p f point next) :
    Suspends δ h p.capture f point (fun ans => (next ans).capture) := by
  apply Suspends.rec (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun h q z pt k _ => Suspends δ h q.capture z pt (fun a => (k a).capture))
    (motive_4 := fun _ _ _ _ _ _ => True) (motive_5 := fun _ _ _ _ _ => True) (t := paused)
  all_goals intros
  all_goals try exact True.intro
  · exact .here
  · exact .yielded
  · exact .saveGenerator (by assumption) (by assumption)
  · exact .step (by assumption) (by assumption)
  · exact .nested (by assumption) (by assumption)
  · exact .afterLoop (by assumption) (by assumption)
  · simp only [through_loop]; exact .inLoop (by assumption)
  · exact .nextIteration (by assumption) (by assumption)

def task (r : Realm) (p : Program Value) : Statement :=
  completed r do return .returnValue (← p)

theorem pause_task {p : Program Value} {k : Outcome Value → Program Value}
    (paused : Suspends δ h p f point k) :
    Suspends δ h (task r p) f point (fun ans => task r (k ans)) :=
  extend_suspension (pause_capture (extend_suspension paused _)) _

theorem task_ok {p : Program Value} (ran : Runs δ h p f (.ok v)) :
    Runs δ h (task r p) f (.ok (.returnValue v)) := by
  apply Runs.bind_normal (Runs.bind_normal (k := fun x => Program.done (Completion.returnValue x))
    ran .done).capture
  exact .done

theorem task_error {p : Program Value} (ran : Runs δ h p m (.error reason))
    (thrown : Runs δ m (thrownValue r reason) f (.ok v)) :
    Runs δ h (task r p) f (.ok (.throw v)) := by
  cases reason
  · cases thrown
  · apply Runs.bind_normal (Runs.bind_abrupt (k := fun x => Program.done (Completion.returnValue x))
      ran).capture
    exact Runs.bind_normal thrown .done
  · apply Runs.bind_normal (Runs.bind_abrupt (k := fun x => Program.done (Completion.returnValue x))
      ran).capture
    exact Runs.bind_normal thrown .done

theorem no_normal_await (v : Value) : ¬ Runs δ h (await r v) f (.ok w) := by
  rw [SimpleAudit.await_run]
  rintro ⟨_,_,bad⟩
  contradiction

theorem start {p : Program Value} {cap : PromiseCapability} {ctx : ExecutionContext}
    (capability : Runs δ h (newIntrinsicCapability r) m (.ok cap))
    (top : m.contexts.head? = some ctx)
    (execution : AsyncRun δ m ctx cap (task r p) f) :
    Runs δ h (asyncBuiltin r p) f (.ok (.object cap.promise)) := by
  apply Runs.bind_normal capability
  refine .step .contexts ?_
  simp only [Program.bind,Bind.bind,top]
  exact .step .resolve (.startAsync execution .done)

end Ecma262.Runtime.ArrayFromAsync
