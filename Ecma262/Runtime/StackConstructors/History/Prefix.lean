module

public import Ecma262.Runtime.StackConstructors

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StackConstructors.History
open CollectionKeys.Methods

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {r : Realm} {h mid final : Heap} {o : ObjectId}
  {mode : Bool} {c : Cell} {s : DisposableSlots} {args : List Value} {waiter : Option AwaitOp}

/-- The first portion of the intrinsic dispose algorithm ends before
any callback can execute. A repeated invocation returns no work. -/
def beginDispose (mode : Bool) (o : ObjectId) : Program (Option (List DisposableResource)) := do
  let c ← read o
  let some s := c.stackSlots mode | .raise .typeError
  if s.disposed then return none
  write o (c.withStack mode {s with disposed := true})
  return some s.resources

def continueDispose (r : Realm) (waiter : Option AwaitOp) :
    Option (List DisposableResource) → Program Value
  | none => .done .undefined
  | some xs => (disposeResources r xs Async.normal waiter).bind deliver

/-- Program equality is stronger than an equality of completed runs.
An await or throw in the continuation does not alter this prefix. -/
theorem factor (r : Realm) (mode : Bool) (o : ObjectId) (args : List Value)
    (waiter : Option AwaitOp) :
    disposableMethod r mode .dispose (.object o) args waiter =
      (beginDispose mode o).bind (continueDispose r waiter) := by
  simp only [disposableMethod,Bind.bind,requireObject,done_bind,beginDispose,Program.bind_assoc]
  congr 1
  funext c
  cases brand : c.stackSlots mode with
  | none => rfl
  | some s =>
    simp only [disposeStack]
    cases s.disposed <;> simp only [ite_true,Bool.false_eq_true,ite_false,Program.bind_assoc] <;> rfl

theorem begin_iff (found : h.objects o = some c) (brand : c.stackSlots mode = some s) :
    Runs δ h (beginDispose mode o) final out ↔
      if s.disposed then final = h ∧ out = .ok none
      else final = mark h mode o c s ∧ out = .ok (some s.resources) := by
  simp only [beginDispose,Bind.bind,read_at found,brand]
  by_cases test : s.disposed = true
  · rw [ite_eq_left test,ite_eq_left test]
    exact finish
  · rw [ite_eq_right test,ite_eq_right test,write_at found]
    exact finish

theorem entry_normal (found : h.objects o = some c) (brand : c.stackSlots mode = some s) :
    Conventions.AlwaysNormal δ h (beginDispose mode o) := by
  intro final err run
  rw [begin_iff found brand] at run
  split at run <;> cases run.2

private def signal : {α : Type} → Command α → Prop
  | _,.suspendAt _ | _,.yieldValue _ => True
  | _,_ => False

private theorem immediate {cmd : Command α} (ok : ¬signal cmd) :
    ¬ Suspends δ h (Program.issue cmd) final point next := by
  intro pause
  cases pause with
  | here | yielded => exact ok True.intro
  | step _ rest => cases rest

theorem uninterrupted (found : h.objects o = some c) (brand : c.stackSlots mode = some s) :
    ¬ Suspends δ h (beginDispose mode o) final point next := by
  intro pause
  simp only [beginDispose,Bind.bind] at pause
  rcases SimpleAudit.split_suspension pause with ⟨_,bad,_⟩|⟨_,_,read,rest⟩
  · exact absurd bad (immediate (fun h => h))
  obtain ⟨_,live,rfl,eq⟩ := EnvironmentRecords.issued read
  cases eq
  cases Option.some.inj (live.symm.trans found)
  simp only [brand] at rest
  split at rest
  · cases rest
  · rcases SimpleAudit.split_suspension rest with ⟨_,bad,_⟩|⟨_,_,_,bad⟩
    · exact absurd bad (immediate (fun h => h))
    · cases bad

theorem invocation (found : h.objects o = some c) (brand : c.stackSlots mode = some s) :
    Runs δ h (disposableMethod r mode .dispose (.object o) args waiter) final out ↔
      ∃ mid pending, Runs δ h (beginDispose mode o) mid (.ok pending) ∧
        Runs δ mid (continueDispose r waiter pending) final out := by
  rw [factor,Conventions.bang_iff (entry_normal found brand)]

theorem suspension (found : h.objects o = some c) (brand : c.stackSlots mode = some s) :
    Suspends δ h (disposableMethod r mode .dispose (.object o) args waiter) final point next ↔
      ∃ mid pending, Runs δ h (beginDispose mode o) mid (.ok pending) ∧
        Suspends δ mid (continueDispose r waiter pending) final point next := by
  rw [factor,SimpleAudit.suspension_iff]
  exact or_iff_right fun ⟨_,pause,_⟩ => uninterrupted found brand pause

/-- The abstract allocation transition has only fresh successful
outcomes. If there is no fresh identity, no pending move run exists.
There is no spurious out-of-memory throw transition in the model. -/
theorem move_progress (found : h.objects o = some c) (brand : c.stackSlots mode = some s)
    (ready : s.disposed = false) :
    ((∃ final out, Runs δ h (disposableMethod r mode .move (.object o) args waiter) final out) ↔
      ∃ dst, h.objects dst = none) ∧
    (∀ final err, ¬ Runs δ h (disposableMethod r mode .move (.object o) args waiter) final
      (.error err)) := by
  constructor
  · constructor
    · rintro ⟨_,_,run⟩
      obtain ⟨dst,free,_⟩ := (move found brand ready).mp run
      exact ⟨dst,free⟩
    · rintro ⟨dst,free⟩
      exact ⟨_,_,(move found brand ready).mpr ⟨dst,free,rfl,rfl⟩⟩
  · intro final err run
    obtain ⟨_,_,_,bad⟩ := (move found brand ready).mp run
    contradiction

end Ecma262.Runtime.StackConstructors.History
