import Ecma262.Runtime.ImportSchedule.Transitions

namespace Checks.ImportQueue
open Ecma262 Grammar Runtime ImportSchedule ImportSchedule.Mixed

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable (r : Realm) (a b : Node)

/-- The relation-based proof applies to a nonempty generated execution. -/
theorem realized :
    ∃ mid hs, Runs (ecmaDispatch r) (allocated r a b)
        (innerModuleLoading r 0 entry graphModuleLoader) mid (.ok ()) ∧
      Runs (ecmaDispatch r) mid (DynamicImport.load r (.realm r.identity) asyncRequest dynamicCap)
        (hs 0) (.ok ()) ∧
      hs 0 = issued r a b ∧
      (∀ n, Transition (ecmaDispatch r) resolve n (hs n) (hs (n+1))) ∧
      Contract (ecmaDispatch r) hs (selected hs) := by
  obtain ⟨g,d⟩ := issue r a b
  have steps := ((Exact.generated r a b .issued (hs := trace r a b)).mpr rfl).2
  exact ⟨_,_,g,d,rfl,steps,(Exact.contract_of_runs r a b g d steps).2.2.2⟩

/-- Arbitrary tails can contain duplicates of the just-completed request
as well as requests unrelated to this graph. The nested request goes
behind all of them. No premise constrains the callback's output. -/
theorem appended (caller : Realm) (gs : List LoadRequest) (ds : List DynamicLoadRequest)
    {f : Heap} {out : Outcome Unit}
    (run : Runs (ecmaDispatch r)
      {issued r a b with loadRequests := first :: gs,dynamicRequests := ds}
      (finishLoadingImportedModule caller 0 (.ok Mixed.child)) f out) :
    out = .ok () ∧ f.loadRequests = gs ++ [second] ∧ f.dynamicRequests = ds := by
  obtain ⟨rfl,result⟩ := (Exact.loadChild r a b caller _ rfl rfl rfl rfl).unique run
  exact ⟨result,rfl,rfl⟩

theorem dynamic_first (caller : Realm) (gs : List LoadRequest) (ds : List DynamicLoadRequest)
    {f : Heap} {out : Outcome Unit}
    (run : Runs (ecmaDispatch r)
      {issued r a b with loadRequests := gs,dynamicRequests := dynamic r :: ds}
      (finishDynamicImport caller 0 (.error .undefined)) f out) :
    out = .ok () ∧ f.loadRequests = gs ∧ f.dynamicRequests = ds ∧
    f.rejectionEvents = [(dynamicCap.promise,false)] := by
  obtain ⟨rfl,result⟩ := (Exact.failExtra r caller _ rfl rfl rfl rfl rfl).unique run
  exact ⟨result,rfl,rfl,rfl⟩

theorem graph_first (caller : Realm) (gs : List LoadRequest) (ds : List DynamicLoadRequest)
    {f : Heap} {out : Outcome Unit}
    (run : Runs (ecmaDispatch r)
      {heap r a b .appended with loadRequests := second :: gs,dynamicRequests := ds}
      (finishLoadingImportedModule caller 0 (.error .undefined)) f out) :
    out = .ok () ∧ f.loadRequests = gs ∧ f.dynamicRequests = ds ∧
    f.rejectionEvents = [(graphCap.promise,false)] := by
  obtain ⟨rfl,result⟩ := (Exact.failChild r b caller _ rfl rfl rfl rfl rfl rfl).unique run
  exact ⟨result,rfl,rfl,rfl⟩


/-- Duplicate requests and a non-head index. A dynamic module referrer
takes the common module-history path rather than the realm cache. -/
def nested : DynamicLoadRequest := ⟨.module entry,asyncRequest,dynamicCap⟩

def repeated : Heap := {issued r a b with dynamicRequests := [nested,nested,dynamic r]}

theorem shared_history (host : Host) (caller : Realm) (reason : Value) :
    ∃ f, Runs (ecmaDispatch r {} host) (repeated r a b)
        (finishDynamicImport caller 1 (.error reason)) f (.ok ()) ∧
      f.loadRequests = [first] ∧ f.dynamicRequests = [nested,dynamic r] ∧
      f.modules entry = some {source r a dependency with failedRequests := [asyncRequest]} ∧
      f.importHistory = (repeated r a b).importHistory ∧
      (f.objects dynamicCap.promise).bind Cell.promise = some {state := .rejected reason} ∧
      f.rejectionEvents = [(dynamicCap.promise,false)] ∧
      ∀ g y, Runs (ecmaDispatch r {} host) (repeated r a b)
        (finishDynamicImport caller 1 (.error reason)) g y → g = f ∧ y = .ok () := by
  let x : Rejection.Fresh (repeated r a b) dynamicCap :=
    ⟨r,dynamicRecord,closure r dynamicRecord true,promise r,rfl,rfl,rfl⟩
  have ready : Rejection.Open (repeated r a b) asyncRequest (.module entry)
      (Rejection.failedModule (repeated r a b) entry (source r a dependency) asyncRequest) :=
    .module rfl rfl rfl
  obtain ⟨f,all⟩ := Rejection.dynamic r {} host none reason (i := 1) (d := nested)
    (h := repeated r a b) rfl ready x
  obtain ⟨proof,mods,hist⟩ := all caller
  exact ⟨f,proof.execution.run,proof.graph,proof.dynamic,by rw [mods];rfl,hist,proof.settled,proof.tracked,
    fun _ _ => proof.execution.unique⟩

end Checks.ImportQueue
