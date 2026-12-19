module

public import Ecma262.Runtime.WeakContinuity.Work

@[expose] public section

namespace Ecma262.Runtime.WeakContinuity
open WeakConstructors WeakModel WeakProcessing

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

/-- An execution certificate between cuts in a host trace, projected to
one agent. Each edge is an execution in the schedule's actual heap,
a host-authorized clear, or a registered simultaneous collection.
There is no edge for an arbitrary change to an unspecified heap. -/
inductive Steps {env : JobSchedule.Environment} {t : JobSchedule.Trace} {Q : Type u}
    (hooks : HostHooks env t Q) (agent : Nat) : Nat → Nat → Prop
  | refl : Steps hooks agent n n
  | work (before : Steps hooks agent n i)
      (ran : Work (env.dispatch agent) (t.heap i agent) prog (t.heap (i+1) agent) out) :
      Steps hooks agent n (i+1)
  | clear (before : Steps hooks agent n i) (idle : hooks.clear i agent) :
      Steps hooks agent n (i+1)
  | collect {p : Continuation Q} {b : Batch t i j p}
      (before : Steps hooks agent n i) (registered : hooks.batch i j p b) :
      Steps hooks agent n j

variable {env : JobSchedule.Environment} {t : JobSchedule.Trace} {Q : Type u}
    {hooks : HostHooks env t Q} {a k n i j : Nat} {p : Continuation Q} {b : Batch t i j p}
    {r initial : Realm} {fn o : ObjectId} {v u : Value} {args : List Value} {h : Heap}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

theorem Steps.le (steps : Steps hooks k n i) : n ≤ i := by
  induction steps with
  | refl => exact Nat.le_refl _
  | work _ _ ih | clear _ _ ih => exact Nat.le_succ_of_le ih
  | @collect _ _ _ program b _ _ ih => exact Nat.le_trans ih (Nat.le_of_lt b.interval)

theorem Steps.trans (first : Steps hooks k n i) (next : Steps hooks k i j) :
    Steps hooks k n j := by
  induction next with
  | refl => exact first
  | work _ run ih => exact .work (ih first) run
  | clear _ clear ih => exact .clear (ih first) clear
  | collect _ b ih => exact .collect (ih first) b

theorem cleared (reset : hooks.clear i k) : Frame (t.heap i k) (t.heap (i+1) k) := by
  have eq := (clear_iff.mp (hooks.reset i k reset).2.2).1
  rw [eq]
  exact .keep fun x => x

/-- Collections clear weak payloads, never the identity of the
function object implementing the borrowed method. -/
theorem Steps.method (steps : Steps hooks k n i) (entry : Method r (t.heap n k) fn) :
    Method r (t.heap i k) fn := by
  induction steps with
  | refl => exact entry
  | work _ run ih => exact run.frame.method (ih entry)
  | clear _ reset ih => exact (cleared reset).method (ih entry)
  | @collect _ _ _ program b _ _ ih =>
    obtain ⟨c,found,rest⟩ := ih entry
    rw [b.finish]
    refine ⟨clearCell (program.names.targets k b.sweep.targets) c,?_,rest⟩
    simp only [Sweep.clear,clearHeap,found,Option.map_some]

theorem Steps.empty (steps : Steps hooks k n i) (slot : Slot (t.heap n k) o none) :
    Slot (t.heap i k) o none := by
  induction steps with
  | refl => exact slot
  | work _ run ih => exact run.frame.slot (ih slot)
  | clear _ reset ih => exact (cleared reset).slot (ih slot)
  | @collect _ _ _ program b _ _ ih =>
    obtain ⟨c,found,ref⟩ := ih slot
    rw [b.finish]
    refine ⟨clearCell (program.names.targets k b.sweep.targets) c,?_,?_⟩
    · simp only [Sweep.clear,clearHeap,found,Option.map_some]
    · simp [clearCell,ref,clearTarget]

/-- Even a different agent's alias is protected by the first agent's
kept list. Only the keeping agent must remain synchronous. -/
theorem Steps.protect (steps : Steps hooks k n i)
    (sync : ∀ z, n ≤ z → z < i → hooks.synchronous z a)
    (kept : v ∈ (t.heap n a).keptAlive)
    (same : hooks.names.name a v = hooks.names.name k u)
    (start : Slot (t.heap n k) o (some u)) : Slot (t.heap i k) o (some u) := by
  induction steps with
  | refl => exact start
  | work _ run ih =>
    exact run.frame.slot (ih (fun z lo hi => sync z lo (by omega)) kept start)
  | clear _ reset ih =>
    exact (cleared reset).slot (ih (fun z lo hi => sync z lo (by omega)) kept start)
  | @collect _ _ _ program b before registered ih =>
    have earlier := fun z lo hi => sync z lo (Nat.lt_trans hi b.interval)
    obtain ⟨c,found,ref⟩ := ih earlier kept start
    exact hooks.protected_across_agents registered before.le earlier kept same found ref

local notation "runtime" => ecmaDispatch initial opts host policy

/-- The note following WeakRef.prototype.deref, through public calls.
The caller can save a borrowed method. Its name and properties can be
redefined in the meantime. Both existence and exclusivity of the
second result are proved, with its exact post-call heap. -/
theorem read_again
    (entry : Method r h fn)
    (first : Runs runtime h (call (.object fn) (.object o) args) (t.heap n a) (.ok v))
    (defined : v ≠ .undefined)
    (steps : Steps hooks a n i)
    (sync : ∀ z, n ≤ z → z < i → hooks.synchronous z a)
    (again : List Value) (f : Heap) (out : Outcome Value) :
    Runs runtime (t.heap i a) (call (.object fn) (.object o) again) f out ↔
      f = keep (t.heap i a) v ∧ out = .ok v := by
  have seen := (ordinary entry).mp first
  obtain ⟨kept,slot⟩ := reader (standard_compatible (initial := initial) (opts := opts) (host := host) (policy := policy)) seen defined
  have same := steps.protect sync kept rfl slot
  have still := steps.method ((Frame.keep seen.existing).method entry)
  rw [ordinary still,hit same,ite_eq_right (show v ∉ ([] : List Value) by simp)]

theorem empty_again
    (entry : Method r (t.heap n a) fn) (slot : Slot (t.heap n a) o none)
    (steps : Steps hooks a n i) (f : Heap) (out : Outcome Value) :
    Runs runtime (t.heap i a) (call (.object fn) (.object o) args) f out ↔
      f = t.heap i a ∧ out = .ok .undefined := by
  rw [ordinary (steps.method entry),empty (steps.empty slot)]

end Ecma262.Runtime.WeakContinuity
