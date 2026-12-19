module

public import Ecma262.Runtime.StackConstructors.History.Trace

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StackConstructors.History

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {δ : Dispatch} {r : Realm} {h mid final : Heap} {o : ObjectId}
  {c : Cell} {s : DisposableSlots} {args : List Value} {cap : PromiseCapability}
  {ctx : ExecutionContext} {events : List DisposableMethod}

def afterEntry (r : Realm) : Outcome (Option (List DisposableResource)) → Statement
  | .error err => completed r (.fail err)
  | .ok pending => completed r ((continueDispose r (some (await r)) pending).bind
      (fun v => .done (.returnValue v)))

private theorem capture_bind (p : Program α) (k : α → Program β) :
    (p.bind k).capture = p.capture.bind (fun
      | .ok x => (k x).capture
      | .error e => .done (.error e)) := by
  induction p with
  | endWith out => cases out <;> rfl
  | _ => simp only [Program.bind,Program.capture, *]

theorem task_entry (r : Realm) (o : ObjectId) :
    Async.task r (.object o) = (beginDispose true o).capture.bind (afterEntry r) := by
  simp only [Async.task,completed,factor,Bind.bind,Program.bind_assoc]
  rw [capture_bind,Program.bind_assoc]
  congr 1
  funext result
  cases result <;> rfl

private def signal : {α : Type} → Command α → Prop
  | _,.suspendAt _ | _,.yieldValue _ => True
  | _,_ => False

private theorem instant {cmd : Command α} (ok : ¬signal cmd) :
    ¬ Suspends δ h (Program.issue cmd).capture final point next := by
  intro pause
  cases pause with
  | here | yielded => exact ok True.intro
  | step _ rest => cases rest

private theorem captured_entry :
    ¬ Suspends δ h (beginDispose true o).capture final point next := by
  intro pause
  simp only [beginDispose,Bind.bind] at pause
  rw [capture_bind] at pause
  rcases SimpleAudit.split_suspension pause with ⟨_,bad,_⟩|⟨_,answer,_,rest⟩
  · exact absurd bad (instant (fun h => h))
  cases answer with
  | error => cases rest
  | ok cell =>
    cases brand : cell.stackSlots true with
    | none => simp only [brand] at rest; cases rest
    | some s =>
      simp only [brand] at rest
      split at rest
      · cases rest
      · rw [capture_bind] at rest
        rcases SimpleAudit.split_suspension rest with ⟨_,bad,_⟩|⟨_,answer,_,bad⟩
        · exact absurd bad (instant (fun h => h))
        · cases answer <;> cases bad

theorem task_runs (found : h.objects o = some c) (brand : c.stackSlots true = some s)
    (run : Runs δ h (Async.task r (.object o)) final out) :
    ∃ mid pending, Runs δ h (beginDispose true o) mid (.ok pending) ∧
      Runs δ mid (afterEntry r (.ok pending)) final out := by
  rw [task_entry] at run
  obtain ⟨mid,report,entry,rest⟩ := Conventions.steps_iff.mp run
  obtain ⟨result,rfl,first⟩ := ArgumentAudit.captured entry
  cases result with
  | ok _ => exact ⟨_,_,first,rest⟩
  | error err => exact (entry_normal found brand mid err first).elim

theorem task_waits (found : h.objects o = some c) (brand : c.stackSlots true = some s)
    (pause : Suspends δ h (Async.task r (.object o)) final point next) :
    ∃ mid, Runs δ h (beginDispose true o) mid (.ok (some s.resources)) ∧
      s.disposed = false ∧ mid = mark h true o c s ∧
      Suspends δ mid (afterEntry r (.ok (some s.resources))) final point next := by
  rw [task_entry] at pause
  rcases SimpleAudit.split_suspension pause with ⟨_,bad,_⟩|⟨mid,result,entry,rest⟩
  · exact (captured_entry bad).elim
  obtain ⟨_,eq,first⟩ := ArgumentAudit.captured entry
  cases eq
  have shape := (begin_iff found brand).mp first
  split at shape
  · cases shape.2
    cases rest
  · cases shape.2
    exact ⟨mid,first,Bool.eq_false_iff.mpr (by assumption),shape.1,rest⟩

/-- A thrown capability setup exits before the intrinsic stack body.
Otherwise it is the body of AsyncFunctionStart that contains the
transition, even when the eventual result is a rejected promise. -/
theorem async_entry :
    Runs δ h (action r true .dispose recv args) final out ↔
      (∃ mid cap ctx, Runs δ h (newIntrinsicCapability r) mid (.ok cap) ∧
        mid.contexts.head? = some ctx ∧ AsyncRun δ mid ctx cap (Async.task r recv) final ∧
        out = .ok (.object cap.promise)) ∨
      (∃ err, Runs δ h (newIntrinsicCapability r) final (.error err) ∧ out = .error err) := by
  change Runs δ h (Program.bind (newIntrinsicCapability r) (fun cap =>
    Program.bind (asyncFunctionStart cap (Async.task r recv))
      (fun _ => .done (.object cap.promise)))) final out ↔ _
  rw [Conventions.question_iff]
  apply or_congr_left
  constructor
  · rintro ⟨mid,cap,made,rest⟩
    simp only [asyncFunctionStart,Bind.bind,Program.bind_assoc] at rest
    obtain ⟨_,_,read,tail⟩ := Conventions.steps_iff.mp rest
    obtain ⟨rfl,rfl⟩ := EnvironmentRecords.issued read
    dsimp only [Conventions.continueWith] at tail
    obtain ⟨ctx,active,post⟩ := EnvironmentRecords.required_iff.mp tail
    cases post with
    | startAsync started tail =>
      cases tail
      exact ⟨_,cap,ctx,made,active,started,rfl⟩
  · rintro ⟨mid,cap,ctx,made,active,started,rfl⟩
    refine ⟨mid,cap,made,.step .contexts ?_⟩
    simp only [Program.bind,Bind.bind,active]
    exact .step .resolve (.startAsync started .done)

end Ecma262.Runtime.StackConstructors.History
