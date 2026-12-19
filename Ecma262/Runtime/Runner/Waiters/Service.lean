module

public import Ecma262.Runtime.Runner.Waiters.Admission

@[expose] public section

namespace Ecma262.Runtime.Runner.Waiters.Timers

/-- A finite schedule of Promise batches and timeout jobs. Each timer
runs on an idle stack after pending Promise reactions, and may in turn
enqueue further reactions and timers. -/
inductive Service (δ : Dispatch) (r : Realm) : Heap → Heap → Prop where
  | done (jobs : Promises δ r h batch final) (empty : final.waitTimeouts = []) :
      Service δ r h final
  | timeout (jobs : Promises δ r h batch before)
      (fire : Fires δ before supply job after next) (rest : Service δ r after final) :
      Service δ r h final

variable {δ : Dispatch} {r : Realm} {h f : Heap}

theorem Service.trace (iso : δ.host.isolatedWaiters = true) (path : Service δ r h f) :
    Trace.Between δ h f := by
  induction path with
  | done jobs _ => exact Modules.reached_jobs iso jobs.drained
  | timeout jobs fire _ ih =>
    exact fun prior => ih (fire.trace iso (Modules.reached_jobs iso jobs.drained prior))

theorem Service.ends (path : Service δ r h f) :
    f.contexts = [] ∧ f.promiseJobs = [] ∧ f.waitTimeouts = [] := by
  induction path with
  | done jobs none => exact ⟨jobs.drained.ends.1,jobs.drained.ends.2,none⟩
  | timeout _ _ _ ih => exact ih

structure Settled (δ : Dispatch) (r : Realm) (h : Heap) where
  heap : Heap
  next : Supply
  proof : Service δ r h heap

def service (frames : Frames δ) (r : Realm) (fuel jobLimit : Nat) :
    Nat → Supply → (h : Heap) → Except String (Settled δ r h)
  | count,s,h => do
    let batch ← certifiedDrain frames r fuel jobLimit s h
    match pending : batch.heap.waitTimeouts with
    | [] => return ⟨_,batch.next,.done batch.proof pending⟩
    | job :: rest =>
      match count with
      | 0 => throw "timeout job search exhausted"
      | k+1 =>
        let fired ← fire frames fuel batch.heap batch.next job rest batch.proof.drained.ends.1 pending
        let tail ← service frames r fuel jobLimit k fired.next fired.heap
        return ⟨_,tail.next,.timeout batch.proof fired.proof tail.proof⟩

end Ecma262.Runtime.Runner.Waiters.Timers
