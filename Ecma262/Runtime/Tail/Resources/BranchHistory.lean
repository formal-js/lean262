module

public import Ecma262.Runtime.Tail.Resources.BranchStep

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Branch
open InvariantAudit.Callable (context)
open CallableAudit (frame finish Concise)
open Effects (released Request Target)
open Lexical (atStack short Room)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {h f : Heap} {r initial : Realm} {opts : ScriptSyntax.Options}
  {host : Host} {policy : Option Sort.Policy} {fn g obj : ObjectId} {s : FunctionSlots}
  {id : EnvId} {δ : Dispatch} {n k : Nat} {ids : List EnvId}
local notation "machine" => ecmaDispatch initial opts host policy

/-- One real initialization and branch per entry. The counter in the
index measures the trace. It does not occur in the loop implementation. -/
inductive Walk (δ : Dispatch) (r : Realm) (fn : ObjectId) (s : FunctionSlots) :
    Heap → Nat → List EnvId → Heap → Prop
  | zero {h : Heap} {id : EnvId} {g obj : ObjectId} (link : Linked h r fn s) (room : Space h id g obj)
      (endStep : Runs δ h (enter r s (target fn 0)) (stage h r fn s id g obj 0)
        (.ok (.inr (count 0)))) :
      Walk δ r fn s h 0 [id] (stage h r fn s id g obj 0)
  | succ {h : Heap} {id : EnvId} {g obj : ObjectId} {n : Nat} {ids : List EnvId} {f : Heap} (link : Linked h r fn s) (room : Space h id g obj)
      (invokeStep : Runs δ h (enter r s (target fn (n+1)))
        (released (stage h r fn s id g obj (n+1))) (.ok (.inl (target fn n))))
      (more : Walk δ r fn s (released (stage h r fn s id g obj (n+1))) n ids f) :
      Walk δ r fn s h (n+1) (id :: ids) f

theorem make_walk (cert : Compiled opts r s) (link : Linked h r fn s) (room : Room h k)
    (n : Nat) : ∃ ids f, Walk machine r fn s h n ids f := by
  induction n generalizing h k with
  | zero =>
    have site := entered (link.stack (inheritedFrame h.contexts))
      ((space room).stack (inheritedFrame h.contexts)) 0
    exact ⟨_,_,.zero link (space room) (cert.compact link (space room) site.exit_stop)⟩
  | succ n ih =>
    let next := released (stage h r fn s ⟨k⟩ ⟨k⟩ ⟨k+1⟩ (n+1))
    have site := entered (link.stack (inheritedFrame h.contexts))
      ((space room).stack (inheritedFrame h.contexts)) (n+1)
    have keep : Linked next r fn s := site.toLinked.stack next.contexts
    have can : Room next (k+2) :=
      next_room (h := short h) room r fn s (count (n+1)) next.contexts
    obtain ⟨ids,f,walk⟩ := ih keep can
    exact ⟨_,f,.succ link (space room) (cert.compact link (space room) site.exit_more) walk⟩

theorem stage_agrees (h : Heap) (r : Realm) (fn : ObjectId) (s : FunctionSlots)
    (id : EnvId) (g obj : ObjectId) (n : Nat) (stack other : ContextStack) :
    atStack (stage h r fn s id g obj n) other =
    atStack (ready (atStack h stack) r fn s id g obj (count n)) other :=
  (swap h r fn s id g obj (count n) _ other).trans (swap h r fn s id g obj (count n) _ other).symm

/-- Replay the exact fresh choices using ordinary recursive [[Call]]. No
closed-form arithmetic substitutes for an evaluation in the proof. -/
theorem Walk.recursive (path : Walk machine r fn s h n ids f) (cert : Compiled opts r s)
    (stack : ContextStack) :
    Runs machine (atStack h stack) (invokeAt fn n) (atStack f stack) (.ok (count 0)) := by
  induction path generalizing stack with
  | @zero h id g obj link room =>
    rw [stage_agrees _ _ _ _ _ _ _ _ stack]
    exact cert.invoke (link.stack stack) (room.stack stack)
      (entered (link.stack stack) (room.stack stack) 0).stop
  | @succ h id g obj n ids f link room _ _ ih =>
    let actual := ready (atStack h stack) r fn s id g obj (count (n+1))
    have next := ih (released actual).contexts
    have eq : atStack (released (stage h r fn s id g obj (n+1))) (released actual).contexts =
        released actual := stage_agrees h r fn s id g obj (n+1) stack _
    rw [eq] at next
    have site := entered (link.stack stack) (room.stack stack) (n+1)
    exact cert.invoke (f := atStack f (released actual).contexts) (link.stack stack) (room.stack stack) (site.recurse next rfl)

def execute (r : Realm) (s : FunctionSlots) (fn : ObjectId) (arg : Value) : Program Value := do
  let saved ← Program.issue .contexts
  let answer ← (Program.repeatFrom (Target.mk fn .undefined [arg]) (enter r s)).capture
  Program.issue (.replaceContexts saved)
  Program.endWith answer

theorem Walk.steps (path : Walk δ r fn s h n ids f) :
    Repeats δ h (target fn n) (enter r s) f (.ok (count 0)) := by
  induction path with
  | zero _ _ run => exact .stop run
  | succ _ _ run _ ih => exact .more run ih

theorem Walk.loop (path : Walk δ r fn s h n ids f) :
    Runs δ h (execute r s fn (count n)) (atStack f h.contexts) (.ok (count 0)) := by
  have looped : Runs δ h (Program.repeatFrom (target fn n) (enter r s)) f (.ok (count 0)) :=
    Conventions.repeat_iff.mpr path.steps
  exact .step .contexts (looped.capture.bind_normal (.step .replaceContexts .done))

end Ecma262.Runtime.Tail.Resources.Branch
