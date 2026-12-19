import Ecma262.Runtime.ModuleEval

namespace Checks.ModuleEval
open Ecma262 Ecma262.Runtime Ecma262.Runtime.ModuleEval

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {h h₁ h₂ h₃ h₄ h₅ : Heap} (r : Realm)
    (execute : Execute) (synthetic : Synthetic)

def a : ModuleId := ⟨0⟩
def b : ModuleId := ⟨1⟩
def c : ModuleId := ⟨2⟩

def source (tla : Bool := false) (targets : List ModuleId := []) : ModuleRecord :=
  let req : Grammar.ModuleRequest := {specifier := ⟨[120],by decide⟩}
  let code := ModuleCode.source (.production .Module [] (fun _ => false) [])
    {requests := targets.map fun _ => req} tla
  {realm := r,code,status := .linked,loaded := targets.map fun m => ⟨req,m⟩}

def opened (x : ModuleRecord) (n : Nat) : ModuleRecord :=
  {x with status := .evaluating,dfsAncestorIndex := some n,pendingAsyncDependencies := some 0}

def closed (x : ModuleRecord) (root : ModuleId) : ModuleRecord :=
  {x with status := .evaluated,cycleRoot := some root}

def waiting (root : ModuleId) (order pending : Nat) (parents : List ModuleId)
    (tla : Bool := false) : ModuleRecord :=
  {source r tla with
    status := .evaluatingAsync,cycleRoot := some root,
    asyncEvaluationOrder := .order order, pendingAsyncDependencies := some pending,
    asyncParentModules := parents}

def failed (x : ModuleRecord) (v : Value) : ModuleRecord :=
  {x with status := .evaluated,asyncEvaluationOrder := .done,evaluationError := some v}

theorem old_counter :
    Runs δ h incrementModuleAsyncEvaluationCount {h with moduleOrder := h.moduleOrder+1}
      (.ok h.moduleOrder) := .step .incrementModuleOrder .done

theorem sync_rejection (promise : ObjectId) (cell : Cell) (error : Value)
    (moduleLive : h.modules a = some {realm := r,code := .synthetic [] 0})
    (evaluated : Runs δ h (synthetic a) h₁ (.ok promise))
    (rejected : h₁.objects promise = some {cell with promise := some ⟨.rejected error,false⟩}) :
    let tracked := {h₁ with rejectionEvents := h₁.rejectionEvents ++ [(promise,true)]}
    Runs δ h (evaluateModuleSync synthetic a)
      (tracked.set promise {cell with promise := some ⟨.rejected error,true⟩})
      (.error (.thrown error)) := by
  intro tracked
  refine .step (.readModule moduleLive) ?_
  apply Runs.bind_normal evaluated
  exact .step (.read rejected) (.step .trackRejection (.step (.write rejected) .done))

theorem reuse_cycle_promise (cap : PromiseCapability)
    (live : h.modules b = some (closed (source r) a))
    (root : h.modules a = some {closed (source r) a with topLevelCapability := some cap}) :
    Runs δ h (evaluateCyclicModule r execute synthetic b) h (.ok cap.promise) :=
  .step (.readModule live) (.step (.readModule root) .done)

theorem async_handlers_before_execution (cap : PromiseCapability) (yes no : ObjectId)
    (live : h.modules a = some (waiting r a 0 0 [] true))
    (made : Runs δ h (newIntrinsicCapability r) h₁ (.ok cap))
    (fulfill : Runs δ h₁ (createBuiltinFunction r (.moduleFulfilled a) 0 (.str JSString.empty))
      h₂ (.ok yes))
    (reject : Runs δ h₂ (createBuiltinFunction r (.moduleRejected a) 0 (.str JSString.empty))
      h₃ (.ok no))
    (attached : Runs δ h₃ (performPromiseThen r cap.promise (.object yes) (.object no))
      h₄ (.ok .undefined))
    (run : Runs δ h₄ (execute a (some cap)) h₅ (.ok ())) :
    Runs δ h (executeAsyncModule r execute a) h₅ (.ok ()) := by
  refine .step (.readModule live) ?_
  apply Runs.bind_normal made
  apply Runs.bind_normal fulfill
  apply Runs.bind_normal reject
  apply Runs.bind_normal attached
  exact run

theorem pending_defers_execution (n : Nat)
    (live : h.modules a = some {opened (source r) 0 with pendingAsyncDependencies := some (n+1)}) :
    Runs δ h (startExecution r execute a)
      ({h with moduleOrder := h.moduleOrder+1}.setModule a {opened (source r) 0 with
        pendingAsyncDependencies := some (n+1),asyncEvaluationOrder := .order h.moduleOrder})
      (.ok ()) :=
  .step (.readModule live) (.step .incrementModuleOrder (.step (.writeModule live) .done))

theorem failed_cycle_root (error : Value)
    (child : h.modules b = some (closed (source r) c))
    (root : h.modules c = some (failed (closed (source r) c) error)) :
    Runs δ h (dependency a b [a]) h (.error (.thrown error)) :=
  .step (.readModule child) (.step (.readModule root) .done)

theorem register_with_root
    (child : h.modules b = some (closed (source r) c))
    (root : h.modules c = some (waiting r c 0 0 [b] true))
    (parent : h.modules a = some (opened (source r) 0)) :
    Runs δ h (dependency a b [a])
      ((h.setModule a {opened (source r) 0 with pendingAsyncDependencies := some 1}).setModule c
        (waiting r c 0 0 [b,a] true)) (.ok ()) :=
  .step (.readModule child) (.step (.readModule root) (.step (.readModule root)
    (.step (.readModule parent) (.step (.writeModule parent)
      (.step (.readModule root) (.step (.writeModule root) .done))))))

theorem gather_until_tla
    (start : h.modules a = some {closed (source r) a with asyncParentModules := [b]})
    (middle : h.modules b = some (waiting r b 1 1 [c]))
    (last : h.modules c = some (waiting r c 2 1 [a] true)) :
    Runs δ h (gatherAvailableAncestors a)
      ((h.setModule b (waiting r b 1 0 [c])).setModule c (waiting r c 2 0 [a] true))
      (.ok [b,c]) := by
  refine .step (.readModule start) (.loop ?_ .done)
  refine .more (.step (.readModule middle) (.step (.readModule middle)
    (.step (.writeModule middle) .done))) ?_
  refine .more (.step (.readModule last) (.step (.readModule last)
    (.step (.writeModule last) .done))) ?_
  exact .stop .done

theorem skip_failed_component (e : Value)
    (start : h.modules a = some {closed (source r) a with asyncParentModules := [b]})
    (parent : h.modules b = some (waiting r c 1 1 []))
    (root : h.modules c = some (failed (closed (source r) c) e)) :
    Runs δ h (gatherAvailableAncestors a) h (.ok []) := by
  refine .step (.readModule start) (.loop ?_ .done)
  exact .more (.step (.readModule parent) (.step (.readModule root) .done)) (.stop .done)

theorem late_fulfillment_ignored (e : Value)
    (done : h.modules a = some (failed (waiting r a 0 0 [b]) e)) :
    Runs δ h (moduleFulfilled r execute a) h (.ok .undefined) :=
  .step (.readModule done) .done

theorem rejection_through_cycle (error : Value)
    (one : h.modules a = some (waiting r a 0 0 [b]))
    (two : h.modules b = some (waiting r a 1 1 [a])) :
    Runs δ h (moduleRejected a error)
      ((h.setModule a (failed (waiting r a 0 0 [b]) error)).setModule b
        (failed (waiting r a 1 1 [a]) error)) (.ok .undefined) := by
  refine .loop (response := .ok ()) ?_ .done
  refine .more (.step (.readModule one) (.step (.writeModule one) .done)) ?_
  refine .more (.step (.readModule two) (.step (.writeModule two) .done)) ?_
  exact .more (.step (.readModule rfl) .done) (.stop .done)

theorem execution_order (entries : List (Nat × ModuleId)) :
    ∃ sorted, List.Perm sorted entries ∧ sorted.Pairwise (fun x y => x.1 ≤ y.1) ∧
      orderedIds entries = sorted.map Prod.snd := by
  refine ⟨_,List.mergeSort_perm _ _,?_,rfl⟩
  have sorted := List.pairwise_mergeSort
    (le := fun a b : Nat × ModuleId => decide (a.1 ≤ b.1))
    (by simp only [decide_eq_true_eq]; intros; omega)
    (by simp only [Bool.or_eq_true,decide_eq_true_eq]; intros; omega) entries
  simpa only [decide_eq_true_eq] using sorted

def xa := opened (source r false [b]) 0
def xb := opened (source r false [a]) 1
def low := opened (source r false [a]) 0

def bothOpen (base : Heap) :=
  ((base.setModule a (xa r)).setModule b (xb r)).setModule b (low r)

def cycleResult (base : Heap) :=
  (((bothOpen r base).setModule a (xa r)).setModule b (closed (low r) a)).setModule a
    (closed (xa r) a)

/-- A and B import one another. Returning from B's execution does not
pop B, because the edge to A reduced its lowlink from one to zero. -/
theorem complete_cycle
    (one : h.modules a = some (source r false [b]))
    (two : h.modules b = some (source r false [a])) :
    Runs δ h (innerModuleEvaluation r (fun _ _ => pure ()) synthetic a [] 0)
      (cycleResult r h) (.ok ([],.ok 2)) := by
  refine .loop ?_ .done
  refine .more (.step (.readModule one) (.step (.writeModule one) .done)) ?_
  refine .more (.step (.readModule rfl) (.step .resolve .done)) ?_
  refine .more (.step (.readModule two) (.step (.writeModule two) .done)) ?_
  refine .more (.step (.readModule rfl) (.step .resolve .done)) ?_
  refine .more (.step (.readModule rfl) .done) ?_
  refine .more (.step (.readModule rfl) (.step (.readModule rfl)
    (.step (.writeModule rfl) (.step (.readModule rfl) .done)))) ?_
  refine .more (.step (.readModule rfl) (.step (.readModule rfl) .done)) ?_
  refine .more (.step (.readModule rfl) (.step (.readModule rfl)
    (.step (.writeModule rfl) (.step (.readModule rfl) .done)))) ?_
  refine .more (.step (.readModule rfl) (.step (.readModule rfl)
    (.step (.readModule rfl) (.step (.writeModule rfl)
    (.step (.readModule rfl) (.step (.writeModule rfl) .done)))))) ?_
  exact .stop .done

theorem failing_cycle (error : Value)
    (one : h.modules a = some (source r false [b]))
    (two : h.modules b = some (source r false [a])) :
    Runs δ h (innerModuleEvaluation r (fun _ _ => .fail (.thrown error)) synthetic a [] 0)
      (bothOpen r h) (.ok ([a,b],.error (.thrown error))) := by
  refine .loop ?_ .done
  refine .more (.step (.readModule one) (.step (.writeModule one) .done)) ?_
  refine .more (.step (.readModule rfl) (.step .resolve .done)) ?_
  refine .more (.step (.readModule two) (.step (.writeModule two) .done)) ?_
  refine .more (.step (.readModule rfl) (.step .resolve .done)) ?_
  refine .more (.step (.readModule rfl) .done) ?_
  refine .more (.step (.readModule rfl) (.step (.readModule rfl)
    (.step (.writeModule rfl) (.step (.readModule rfl) .done)))) ?_
  exact .stop (.step (.readModule rfl) .done)

def withCap (cap : PromiseCapability) : ModuleRecord :=
  {source r with topLevelCapability := some cap}

def rejectedRoot (base : Heap) (cap : PromiseCapability) (err : Value) :=
  let pending := opened (withCap r cap) 0
  ((base.setModule a (withCap r cap)).setModule a pending).setModule a
    {pending with status := .evaluated,evaluationError := some err}

theorem top_level_reject (cap : PromiseCapability) (error : Value)
    (initial : h.modules a = some (source r))
    (made : Runs δ h (newIntrinsicCapability r) h₁ (.ok cap))
    (stillLive : h₁.modules a = some (source r))
    (rejected : Runs δ (rejectedRoot r h₁ cap error) (ModuleEval.reject cap error) h₂ (.ok ())) :
    Runs δ h (evaluateCyclicModule r (fun _ _ => .fail (.thrown error)) synthetic a)
      h₂ (.ok cap.promise) := by
  refine .step (.readModule initial) (.step (.readModule initial) ?_)
  apply Runs.bind_normal made
  refine .step (.writeModule stillLive) ?_
  refine .loop (response := .ok ([a],.error (.thrown error)))
    (.more (.step (.readModule rfl) (.step (.writeModule rfl) .done))
      (.stop (.step (.readModule rfl) .done))) ?_
  refine .step (.readModule rfl) (.step (.writeModule rfl) (.step (.readModule rfl) ?_))
  simp only [Program.bind,Option.any,Value.sameValue,decide_true]
  apply Runs.bind_normal rejected
  exact .done

theorem fulfill_root (cap : PromiseCapability)
    (live : h.modules a = some {waiting r a 1 0 [] true with topLevelCapability := some cap})
    (resolved : Runs δ (h.setModule a {waiting r a 1 0 [] true with
        topLevelCapability := some cap,status := .evaluated,asyncEvaluationOrder := .done})
      (ModuleEval.resolve cap) h₁ (.ok ()))
    (settled : h₁.modules a = some {waiting r a 1 0 [] true with
        topLevelCapability := some cap,status := .evaluated,asyncEvaluationOrder := .done}) :
    Runs δ h (moduleFulfilled r execute a) h₁ (.ok .undefined) := by
  have done : Runs δ h (finishAsync a {waiting r a 1 0 [] true with
      topLevelCapability := some cap}) h₁ (.ok ()) :=
    .step (.writeModule live) resolved
  unfold moduleFulfilled
  apply Runs.bind_normal (a := ()) (h' := h₁)
  · refine .step (.readModule live) ?_
    apply Runs.bind_normal done
    refine .step (.readModule settled) ?_
    refine .loop (response := .ok []) (.stop .done) ?_
    have sorted : orderedIds [] = [] := by simp [orderedIds]
    simp only [Program.bind,sortAncestors,List.mapM_nil,bind,pure,Program.done,sorted]
    exact .done
  · exact .done

end Checks.ModuleEval
