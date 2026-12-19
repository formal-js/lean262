module

public import Ecma262.Runtime.Tail.Resources.ScriptBranchPath

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.ScriptBranch
open Branch (count Compiled Space ready stage target enter invokeAt)
open Lexical (Room atStack short)
open InvariantAudit.Callable (context)
open Effects (released)
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {h f : Heap} {r : Realm} {s : FunctionSlots} {fn : ObjectId}
  {m n k i j : Nat} {δ : Dispatch} {host : Host} {policy : Option Sort.Policy}
local notation "machine" => ecmaDispatch r {} host policy

theorem Path.keeps {id : EnvId} (p : Path δ r s fn i m h k n f) (before : h.envs id = some e) :
    f.envs id = some e := by
  induction p with
  | stop link room => exact (Branch.space room).retains before
  | go link room _ _ ih => exact ih ((Branch.space room).retains before)

theorem Path.scripts (p : Path δ r s fn i m h k n f) : f.scripts = h.scripts := by
  induction p with
  | stop => rfl
  | go _ _ _ _ ih => exact ih

theorem Path.last (p : Path δ r s fn i m h k n f) : Global f r s fn i m := by
  induction p with
  | stop link room => exact advance link room 0
  | go _ _ _ _ ih => exact ih

/-- Parameter i is initialized in a different environment on every call,
including at the terminal zero test. Neither stack truncation nor a return
may overwrite a previously live binding. -/
theorem Path.parameters (p : Path δ r s fn i m h k n f) (j : Nat) (bound : j ≤ n) :
    f.envs ⟨k+2*j⟩ = some (.function (Branch.filled fn s (count (n-j)))) := by
  induction p generalizing j with
  | stop =>
    obtain rfl := Nat.eq_zero_of_le_zero bound
    exact EnvironmentRecords.at_store
  | @go h f k n link room step more ih =>
    cases j with
    | zero => exact more.keeps EnvironmentRecords.at_store
    | succ j =>
      rw [show k+2*(j+1) = k+2+2*j by omega,Nat.succ_sub_succ_eq_sub]
      exact ih j (by omega)

/-- Entered with either the script or the released caller on top. -/
def AtScript (h : Heap) (i : Nat) :=
  ∃ ctx xs, h.contexts = ctx :: xs ∧ ctx.origin = some (.script i)

theorem next_header (link : Global h r s fn i m) (n k : Nat) :
    AtScript (next h r s fn k n) i :=
  ⟨{realm := r,function := some fn,origin := s.origin},inheritedFrame h.contexts,rfl,link.origin⟩

def iterator (h : Heap) (r : Realm) (s : FunctionSlots) (fn : ObjectId) (k n : Nat) :=
  Branch.begin (short h) r fn s ⟨k⟩ ⟨k⟩ (count n)
def method (h : Heap) (r : Realm) (s : FunctionSlots) (fn : ObjectId) (k n : Nat) :=
  PromiseAudit.entered r r.generatorNext (iterator h r s fn k n)
def generator (h : Heap) (r : Realm) (s : FunctionSlots) (fn : ObjectId) (k n : Nat) :=
  Branch.temporary h r fn s ⟨k⟩ ⟨k⟩ n
def after (h : Heap) (r : Realm) (s : FunctionSlots) (fn : ObjectId) (k n : Nat) :=
  Branch.spent (iterator h r s fn k n) r (context r fn s ⟨k⟩) (count n) ⟨k⟩ ⟨k+1⟩

/-- Lengths at the actual calls during parameter initialization. The
generator is entered by the built-in next, which returns the iterator
result before control goes back to binding and the conditional. -/
structure Activation (δ : Dispatch) (h : Heap) (r : Realm) (s : FunctionSlots)
    (fn : ObjectId) (k n i : Nat) : Prop where
  parameter : Runs δ (Branch.registered (short h) r fn s ⟨k⟩)
    (bindParameters r [Branch.param] [count n] ⟨k⟩ false true)
    (point h r s fn k n) (.ok ())
  intrinsic : Runs δ (iterator h r s fn k n) (call (.object r.generatorNext) (.object ⟨k⟩) [])
    (after h r s fn k n) (.ok (.object ⟨k+1⟩))
  yield : Suspends δ (generator h r s fn k n) (listIteratorBody r [count n])
    (Enumeration.publish r (generator h r s fn k n) ⟨k+1⟩ (count n) false)
    (.yielding (.object ⟨k+1⟩)) Branch.resumeList
  bound : Branch.Bounds h r fn s ⟨k⟩ ⟨k⟩ ⟨k+1⟩ n
  before : (iterator h r s fn k n).contexts.length = 2
  during : (method h r s fn k n).contexts.length = 3
  resumed : (generator h r s fn k n).contexts.length = 4
  returned : (after h r s fn k n).contexts.length = 2
  body : (point h r s fn k n).contexts.length = 2
  active : getActiveScriptOrModule (point h r s fn k n).contexts = some (.script i)
  caller : (released (point h r s fn k n)).contexts.length = 2

theorem activation (link : Global h r s fn i m) (room : Room h k) (top : AtScript h i)
    (n : Nat) : Activation machine h r s fn k n i := by
  obtain ⟨ctx,xs,stack,origin⟩ := top
  have shortStack : (inheritedFrame h.contexts).length = 1 := by
    simp only [stack,inheritedFrame,origin,Option.isSome_some,ite_true,List.length_cons,List.length_nil]
  have free := (Branch.space room).stack (inheritedFrame h.contexts)
  have valid := (link.stack (inheritedFrame h.contexts)).intrinsic
  have code : Branch.Next r (iterator h r s fn k n) :=
    valid.preserves (Heap.get_other _ _ _ _ (valid.other free.generator))
  have saved : (iterator h r s fn k n).generators ⟨k⟩ =
      some (GeneratorFunctions.frame (GeneratorAudit.blank (context r fn s ⟨k⟩)) ⟨k⟩
        (listIteratorBody r [count n])) := by
    simp only [iterator,Branch.begin,Branch.listStart,GeneratorAudit.installedFrame,
      Heap.storeFrame,ite_true]
  have available : (iterator h r s fn k n).objects ⟨k+1⟩ = none :=
    (Heap.get_other _ _ _ _ free.different).trans free.result
  refine ⟨Branch.parameter_run valid free,
    Branch.next code (Heap.get_set ..) saved available,Branch.yields ?_,Branch.bounds ..,
    congrArg Nat.succ shortStack,congrArg (fun x => x+2) shortStack,
    congrArg (fun x => x+3) shortStack,congrArg Nat.succ shortStack,
    congrArg Nat.succ shortStack,?_,congrArg Nat.succ shortStack⟩
  · exact (Heap.get_other _ _ _ _ free.different).trans available
  · change getActiveScriptOrModule (context r fn s ⟨k⟩ :: inheritedFrame h.contexts) = _
    simp only [getActiveScriptOrModule,List.findSome?,context,link.origin]

/-- Indexed observations of the actual n+1 transitions, including the
unique terminal branch. For re-entry the next program starts on the
heap with the caller's transient context fields released. -/
theorem Path.each (p : Path machine r s fn i m h k n f) (top : AtScript h i)
    (j : Nat) (bound : j ≤ n) :
    ∃ a : Heap, let index := k+2*j
      let remaining := n-j
      Activation machine a r s fn index remaining i ∧
      Path machine r s fn i m a index remaining f ∧
      match remaining with
      | 0 => Runs machine a (enter r s (target fn 0)) f (.ok (.inr (count 0)))
      | b+1 => Runs machine a (enter r s (target fn (b+1))) (next a r s fn index b)
          (.ok (.inl (target fn b))) := by
  induction p generalizing j with
  | stop link room step =>
    obtain rfl := Nat.eq_zero_of_le_zero bound
    exact ⟨_,activation link room top 0,.stop link room step,step⟩
  | @go h f k n link room step rest ih =>
    cases j with
    | zero => exact ⟨h,activation link room top (n+1),.go link room step rest,step⟩
    | succ j =>
      rw [show k+2*(j+1) = k+2+2*j by omega,Nat.succ_sub_succ_eq_sub]
      exact ih (next_header link _ _) j (by omega)

end Ecma262.Runtime.Tail.Resources.ScriptBranch
