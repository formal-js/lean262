import Ecma262.Runtime.Runner.History
import Ecma262.Runtime.AtomicWait

namespace Checks.WaiterExecution
open Ecma262 Ecma262.Runtime Ecma262.Runtime.Runner

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 2200

def keyA : Memory.Waiters.Key := ⟨0,0⟩
def keyB : Memory.Waiters.Key := ⟨0,4⟩

def locked (k : Memory.Waiters.Key) : Program Unit := do
  AtomicWait.issue (.enter k)
  AtomicWait.issue (.leave k)

def repeated : Program Unit := do
  locked keyA
  locked keyB
  locked keyA

/-- Fix the clock stream to the epoch for the zero-deadline replay. -/
def testHost : Host := {(isolatedHost 7) with clock := some (fun _ => ⟨0,by decide⟩)}

def run (r : Realm) (p : Program α) :=
  let δ := Runner.dispatch r testHost
  Waiters.checkRuns (δ := δ) rfl (Runner.evaluate δ 32 {} Runner.empty p)

/-- At the second entry to A the immediately preceding release was
on B. Only A's first release supplies an incoming edge. -/
theorem cross_key (r : Realm) :
    ∃ h, Runs (Runner.dispatch r testHost) Runner.empty repeated h (.ok ()) ∧
      Waiters.Verified 7 true h ∧ h.memoryEvents.length = 4 ∧
      h.waiters.edges = [(⟨7,0⟩,⟨7,2⟩)] := by
  let ans := (run r repeated).toOption.get (by rfl)
  exact ⟨ans.heap,ans.proof.1,ans.proof.2,rfl,rfl⟩

def blocking (r : Realm) (timeout : Option Nat) : Program Value := do
  AtomicWait.issue (.enter keyA)
  AtomicWait.waitInSection r keyA .blocking timeout .undefined .undefined

theorem immediate (r : Realm) :
    normal (run r (blocking r (some 0))) = some (.string (lit "ok")) := by rfl

theorem indefinite (r : Realm) : (run r (blocking r none)).isOk = false := by rfl


/-- The finite validity check and the operational derivation yield a
joint witness for the timeout. Its edge is the one created on resume. -/
theorem suspended (r : Realm) :
    let δ := Runner.dispatch r testHost
    ∃ (h : Heap) (ev : Runs δ Runner.empty (blocking r (some 0)) h (.ok (.string (lit "ok"))))
        (w : Memory.ExecutionWitness (Waiters.execution 7 h)),
      Nonempty (Memory.CompletedRuns w (Memory.Platform.ofSettings δ.host.agent)
        (Single.runs (Single.pack ev))) ∧
      h.timeReads = 2 ∧ h.waiters.edges = [(⟨7,0⟩,⟨7,1⟩)] ∧
      (h.waiters.lists keyA).waiters.length = 1 := by
  let ans := (run r (blocking r (some 0))).toOption.get (by rfl)
  exact ⟨ans.heap,ans.proof.1,ans.proof.2.witness,
    ⟨ans.proof.2.completed ans.proof.1⟩,rfl,rfl,rfl⟩

/-- No isolated trace can forge a Synchronize occurrence or attach a
predecessor edge after the fact. -/
theorem no_forgery (block : Bool) :
    ¬Waiters.Trace a block [⟨.synchronize,[]⟩] {} := by
  intro tr
  have mem := (tr.invariant.syncs ⟨a,0⟩).mpr ⟨rfl,rfl⟩
  contradiction

theorem no_backward_edge (tr : Waiters.Trace a block log s)
    (edge : (x,y) ∈ s.edges) (later : y.index ≤ x.index) : False :=
  Nat.not_lt_of_ge later (tr.invariant.edges _ _ edge).2.2

end Checks.WaiterExecution
