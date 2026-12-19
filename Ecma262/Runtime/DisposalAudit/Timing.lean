module

public import Ecma262.Runtime.StackConstructors.History
public import Ecma262.Runtime.StackConstructors.Suppression

@[expose] public section

namespace Ecma262.Runtime.DisposalAudit
open StackConstructors StackConstructors.Async Interfaces

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

variable {δ : Dispatch} {r : Realm} {h mid final : Heap} {index : Nat}

/-- The list entry that an async nullish declaration or use registers.
Unlike a real method returning undefined, this entry need not suspend. -/
def marker : DisposableResource := ⟨none,true,none,by simp⟩

theorem nullish (r : Realm) {v : Value} (nullish : v = .null ∨ v = .undefined) :
    disposableResource r v (disposableKind r true) none = .done (some marker) ∧
    disposableResource r v (disposableKind r false) none = .done none := by
  rcases nullish with rfl|rfl <;> exact ⟨rfl,rfl⟩

theorem skip_marker (r : Realm) (xs : List DisposableResource) (s : State) :
    cursor r (marker :: xs) s = cursor r xs (true,s.2) := by
  simp only [cursor,List.forIn_cons]
  rfl

theorem markers (r : Realm) (n : Nat) (xs : List DisposableResource) (s : State) :
    cursor r (List.replicate (n+1) marker ++ xs) s =
      cursor r xs (true,s.2) := by
  induction n generalizing s with
  | zero => exact skip_marker r xs s
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, skip_marker]
    exact ih (true,s.2)

theorem sole_await (r : Realm) (n : Nat) (pending : Completion) :
    disposeResources r (List.replicate (n+1) marker) pending (some (await r)) =
      (await r .undefined).bind (fun _ => .done pending) := by
  rw [initial,List.reverse_replicate,←List.append_nil (List.replicate _ _),markers]
  rfl

theorem already_awaited (r : Realm) (n : Nat) (needs : Bool) (pending : Completion) :
    cursor r (List.replicate n marker) (needs,true,pending) = .done pending := by
  cases n
  · cases needs <;> rfl
  · rw [←List.append_nil (List.replicate _ _),markers]
    rfl

/-- A run of absent methods before a synchronous disposer forces one
await *before* its call. This await clears needsAwait, but deliberately
leaves hasAwaited false for any later run of absent methods. -/
theorem before_sync (r : Realm) (n : Nat) (xs : List DisposableResource)
    (item : DisposableResource) (sync : item.asyncDispose = false)
    (needs : Bool) (pending : Completion) :
    cursor r (List.replicate (n+1) marker ++ item :: xs) (needs,false,pending) =
      (await r .undefined).bind (fun _ => cursor r (item :: xs) (false,false,pending)) := by
  rw [markers]
  cases item with
  | mk value flag fn ok =>
    change flag = false at sync
    subst flag
    simp only [cursor,List.forIn_cons,Bind.bind,Program.bind_assoc]
    change Program.bind ((await r .undefined).bind _) _ = _
    rw [Program.bind_assoc]
    rfl

def afterAwait (r : Realm) (rest : α → Statement) : Outcome α → Statement
  | .ok v => finishTask r (rest v)
  | .error e => completed r (.fail e)

theorem task_bind (p : Program α) (rest : α → Statement) :
    finishTask r (p.bind rest) = p.capture.bind (afterAwait r rest) := by
  induction p with
  | endWith out => cases out <;> rfl
  | _ => simp only [finishTask,completed,Bind.bind,Program.bind,Program.capture] at *; simp only [*]

theorem markers_suspend {n : Nat} {pending : Completion}
    (ready : Runs δ h (prepareAwait r .undefined) mid (.ok index)) :
    Suspends δ h (finishTask r
      (disposeResources r (List.replicate (n+1) marker) pending (some (await r))))
      mid (.awaitAt index) (afterAwait r (fun _ => .done pending)) := by
  rw [sole_await, task_bind]
  exact await_capture_then ready _

end Ecma262.Runtime.DisposalAudit
