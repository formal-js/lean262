module

public import Ecma262.Runtime.Tail.Resources.ScriptBranchCall

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.ScriptBranch
open Branch (count Compiled Space ready stage reference target exit enter invokeAt body)
open Lexical (Room atStack short)
open InvariantAudit.Callable (context)
open Effects (released)
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {h f : Heap} {r : Realm} {s : FunctionSlots} {fn : ObjectId}
  {m n k i : Nat} {δ : Dispatch} {host : Host} {policy : Option Sort.Policy}
local notation "machine" => ecmaDispatch r {} host policy

/-- Use one new lexical record, a list iterator and a result object per
activation. The lexical and object stores have disjoint address spaces. -/
def point (h : Heap) (r : Realm) (s : FunctionSlots) (fn : ObjectId) (k n : Nat) :=
  stage h r fn s ⟨k⟩ ⟨k⟩ ⟨k+1⟩ n

def next (h : Heap) (r : Realm) (s : FunctionSlots) (fn : ObjectId) (k n : Nat) :=
  released (point h r s fn k (n+1))

/-- Every index in a path has an actual execution of the compact entry
program. Its termination test is the ECMAScript conversion of x to Boolean.
Here m is the global x. Only n, the activation's argument, decreases. -/
inductive Path (δ : Dispatch) (r : Realm) (s : FunctionSlots) (fn : ObjectId) (i m : Nat) :
    Heap → Nat → Nat → Heap → Prop
  | stop {h : Heap} {k : Nat}
      (link : Global h r s fn i m) (space : Room h k)
      (step : Runs δ h (enter r s (target fn 0)) (point h r s fn k 0) (.ok (.inr (count 0)))) :
      Path δ r s fn i m h k 0 (point h r s fn k 0)
  | go {h f : Heap} {k n : Nat}
      (link : Global h r s fn i m) (space : Room h k)
      (step : Runs δ h (enter r s (target fn (n+1))) (next h r s fn k n)
        (.ok (.inl (target fn n))))
      (rest : Path δ r s fn i m (next h r s fn k n) (k+2) n f) :
      Path δ r s fn i m h k (n+1) f

theorem advance (link : Global h r s fn i m) (room : Room h k) (n : Nat) :
    Global (point h r s fn k n) r s fn i m :=
  (link.stack (inheritedFrame h.contexts)).activation
    ((Branch.space room).stack (inheritedFrame h.contexts)) n

theorem make (cert : Compiled {} r s) (link : Global h r s fn i m) (room : Room h k)
    (n : Nat) : ∃ f, Path machine r s fn i m h k n f := by
  induction n generalizing h k with
  | zero =>
    have site := (link.stack (inheritedFrame h.contexts)).inner (δ := machine)
      ((Branch.space room).stack (inheritedFrame h.contexts)) 0
    exact ⟨_,.stop link room (link.bounded_step cert (Branch.space room)
      (site.x.bind_normal (site.x.bind_normal .done)))⟩
  | succ n ih =>
    have site := (link.stack (inheritedFrame h.contexts)).inner (δ := machine)
      ((Branch.space room).stack (inheritedFrame h.contexts)) (n+1)
    have current := advance link room (n+1)
    let later := (next h r s fn k n).contexts
    have fresh : Room (next h r s fn k n) (k+2) :=
      Branch.next_room (h := short h) room r fn s (count (n+1)) later
    obtain ⟨f,path⟩ := ih (current.stack later) fresh
    exact ⟨f,.go link room (link.bounded_step cert (Branch.space room)
      (site.next current)) path⟩

/-- The omitted tails of the callers may be restored arbitrarily. Saved
generator continuations, object identities and environment records in the
ordinary execution still agree with the compact trace. -/
theorem Path.replay (path : Path machine r s fn i m h k n f)
    (cert : Compiled {} r s) (xs : ContextStack) :
    Runs machine (atStack h xs) (invokeAt fn n) (atStack f xs) (.ok (count 0)) := by
  induction path generalizing xs with
  | @stop h k link room =>
    unfold point
    rw [Branch.stage_agrees _ _ _ _ _ _ _ _ xs]
    exact (link.stack xs).ordinary_step cert ((Branch.space room).stack xs)
      ((link.stack xs).inner ((Branch.space room).stack xs) 0).done
  | @go h f k n link room _ _ ih =>
    let ordinary := ready (atStack h xs) r fn s ⟨k⟩ ⟨k⟩ ⟨k+1⟩ (count (n+1))
    have again := ih (released ordinary).contexts
    have eq : atStack (next h r s fn k n) (released ordinary).contexts = released ordinary :=
      Branch.stage_agrees h r fn s ⟨k⟩ ⟨k⟩ ⟨k+1⟩ (n+1) xs _
    rw [eq] at again
    have current := (link.stack xs).activation ((Branch.space room).stack xs) (n+1)
    have site := (link.stack xs).inner (δ := machine) ((Branch.space room).stack xs) (n+1)
    exact (link.stack xs).ordinary_step (f := atStack f (released ordinary).contexts)
      cert ((Branch.space room).stack xs) (site.tail current again)

theorem Path.repeats (path : Path δ r s fn i m h k n f) :
    Repeats δ h (target fn n) (enter r s) f (.ok (count 0)) := by
  induction path with
  | stop _ _ step => exact .stop step
  | go _ _ step _ ih => exact .more step ih

theorem Path.loop (path : Path δ r s fn i m h k n f) :
    Runs δ h (Branch.execute r s fn (count n)) (atStack f h.contexts) (.ok (count 0)) := by
  have work : Runs δ h (Program.repeatFrom (target fn n) (enter r s)) f (.ok (count 0)) :=
    Conventions.repeat_iff.mpr path.repeats
  exact .step .contexts (work.capture.bind_normal (.step .replaceContexts .done))

end Ecma262.Runtime.Tail.Resources.ScriptBranch
