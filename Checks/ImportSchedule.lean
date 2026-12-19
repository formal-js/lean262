import Ecma262.Runtime.ImportSchedule

namespace Checks.ImportSchedule
open Ecma262 Grammar Runtime Runtime.ImportSchedule Mixed

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable (r : Realm) (a b : Node)

/-- These really are deferred calls from the two public issue paths,
followed by an infinite contract witness, not a postulated response. -/
theorem deferred :
    ∃ hs sel, Runs (ecmaDispatch r) (allocated r a b)
        (innerModuleLoading r 0 entry graphModuleLoader) (started r a b) (.ok ()) ∧
      Runs (ecmaDispatch r) (started r a b)
        (DynamicImport.load r (.realm r.identity) asyncRequest dynamicCap) (hs 0) (.ok ()) ∧
      (hs 0).loadRequests = [first] ∧ (hs 0).dynamicRequests = [dynamic r] ∧
      Contract (ecmaDispatch r) hs sel := by
  obtain ⟨graph,dyn⟩ := issue r a b
  exact ⟨trace r a b,_,graph,dyn,rfl,rfl,contract r a b⟩

theorem callbacks :
    Runs (ecmaDispatch r) (trace r a b 0) (finishLoadingImportedModule r 0 (.ok Mixed.child))
      (trace r a b 1) (.ok ()) ∧
    (trace r a b 1).loadRequests = [second] ∧
    Runs (ecmaDispatch r) (trace r a b 1) (finishDynamicImport r 0 (.error .undefined))
      (trace r a b 2) (.ok ()) ∧
    (trace r a b 2).loadRequests = [second] ∧
    Runs (ecmaDispatch r) (trace r a b 2) (finishLoadingImportedModule r 0 (.error .undefined))
      (trace r a b 3) (.ok ()) := by
  exact ⟨loadChild r a b (trace r a b 0) rfl rfl rfl rfl,rfl,
    failExtra r (trace r a b 1) rfl rfl rfl rfl rfl,rfl,
    failChild r b (trace r a b 2) rfl rfl rfl rfl rfl rfl⟩

theorem final_state (n : Nat) :
    let h := trace r a b (3+n)
    h.loadRequests = [] ∧ h.dynamicRequests = [] ∧
    h.modules entry = some {source r a dependency with loaded := [⟨dependency,Mixed.child⟩]} ∧
    h.modules Mixed.child = some {source r b missing with failedRequests := [missing]} ∧
    h.loadingStates 0 = some {extended with isLoading := false} ∧
    h.importHistory (.realm r.identity) = ⟨[],[asyncRequest]⟩ ∧
    (h.objects dynamicCap.promise).bind Cell.promise = some {state := .rejected .undefined} ∧
    (h.objects graphCap.promise).bind Cell.promise = some {state := .rejected .undefined} ∧
    h.rejectionEvents = [(dynamicCap.promise,false),(graphCap.promise,false)] := by
  unfold trace Machine.trace
  rw [quiescent]
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl⟩
  change (if ImportReferrer.realm r.identity = .realm r.identity then
    ImportHistory.mk [] [asyncRequest] else {}) = _
  exact ite_eq_left rfl

/-- Queue-level worst case: appending an indistinguishable copy of every
serviced item keeps both queues full. A value-only test would falsely
identify the third dynamic request with the first. -/
def full (g : LoadRequest) (d : DynamicLoadRequest) : Heap where
  objects := fun _ => none
  envs := fun _ => none
  loadRequests := [g]
  dynamicRequests := [d,d,d]

theorem third (g : LoadRequest) (d : DynamicLoadRequest) :
    Wait (fun _ => full g d) 0 (.dynamic 2) 5 ∧
      ∀ k, Wait (fun _ => full g d) 0 (.dynamic 2) k → k = 5 := by
  let hs := fun (_ : Nat) => full g d
  have frame : ∀ n, Preserves (hs n) (hs (n+1)) (selected hs n) := by
    intro n
    unfold selected
    cases graphTurn n
    · exact ⟨List.prefix_rfl,List.prefix_append [d,d] [d]⟩
    · exact ⟨List.nil_prefix,List.prefix_rfl⟩
  have busy : ∀ n, 0 < (hs n).loadRequests.length ∧ 0 < (hs n).dynamicRequests.length :=
    fun _ => ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩
  obtain ⟨k,_,w⟩ := bounded frame 0 (.dynamic 2) (Nat.lt_succ_self 2)
  have time : k = 5 := w.saturated busy
  exact ⟨time ▸ w,fun _ wait => wait.saturated busy⟩

end Checks.ImportSchedule
