module

public import Ecma262.Runtime.ImportSchedule.Rejection

@[expose] public section

namespace Ecma262.Runtime.ImportSchedule.Mixed.Exact
open Grammar

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable (r : Realm) (a b : Node)

def queues (h : Heap) (gs : List LoadRequest) (ds : List DynamicLoadRequest) : Heap :=
  {h with loadRequests := gs,dynamicRequests := ds}

/-- The initial hooks append behind any unrelated pending entries. -/
theorem issueMany (gs : List LoadRequest) (ds : List DynamicLoadRequest) :
    let before := queues (allocated r a b) gs ds
    let mid := queues (started r a b) (gs ++ [first]) ds
    let after := queues (issued r a b) (gs ++ [first]) (ds ++ [dynamic r])
    Determined (ecmaDispatch r) before (innerModuleLoading r 0 entry graphModuleLoader) mid (.ok ()) ∧
    Determined (ecmaDispatch r) mid (DynamicImport.load r (.realm r.identity) asyncRequest dynamicCap)
      after (.ok ()) := by
  intro before mid after
  constructor
  · refine .loop ?_ .done
    refine .more (.step (.readLoadingState rfl) (.step (.readModule rfl)
      (.step (.writeLoadingState rfl) .done))) ?_
    refine .more (.step (.readLoadingState rfl) (.step .supportedAttributes
      (.step (.readModule rfl) (.nestedStep (.host .done)
        (.step .requestModule .done))))) ?_
    refine .more (.step (.readLoadingState rfl) (.step (.writeLoadingState rfl) .done)) ?_
    exact .stop .done
  · exact .nestedStep (.host .done) (.step .requestDynamic .done)

theorem issue :
    Determined (ecmaDispatch r) (allocated r a b)
      (innerModuleLoading r 0 entry graphModuleLoader) (started r a b) (.ok ()) ∧
    Determined (ecmaDispatch r) (started r a b)
      (DynamicImport.load r (.realm r.identity) asyncRequest dynamicCap) (issued r a b) (.ok ()) := by
  exact issueMany r a b [] []

variable (realm : Realm)

theorem loadChild (h : Heap) (queued : h.loadRequests[0]? = some first)
    (ref : h.modules entry = some (source r a dependency))
    (target : h.modules child = some (source r b missing))
    (active : h.loadingStates 0 = some waiting) :
    Determined (ecmaDispatch r) h (finishLoadingImportedModule realm 0 (.ok child))
      (appendChild r a h) (.ok ()) := by
  refine .step (.takeRequest queued) (.step (.readModule target)
    (.step (.readModule ref) (.step (.writeModule ref) ?_)))
  refine .loop ?_ .done
  refine .more (.step (.readLoadingState active) .done) ?_
  refine .more (.step (.readLoadingState active) (.step (.readModule target)
    (.step (.writeLoadingState active) .done))) ?_
  refine .more (.step (.readLoadingState rfl) (.step .supportedAttributes
    (.step (.readModule target) (.nestedStep (.host .done)
      (.step .requestModule .done))))) ?_
  refine .more (.step (.readLoadingState rfl) (.step (.writeLoadingState rfl) .done)) ?_
  exact .stop .done

theorem failChild (h : Heap) (queued : h.loadRequests[0]? = some second)
    (ref : h.modules child = some (source r b missing))
    (active : h.loadingStates 0 = some extended)
    (fn : h.objects graphCap.reject = some (closure r graphRecord true))
    (live : h.promiseRecords graphRecord = some (.once (some graphCap.promise)))
    (pending : h.objects graphCap.promise = some (promise r)) :
    Determined (ecmaDispatch r) h (finishLoadingImportedModule realm 0 (.error .undefined))
      (failGraph r b h) (.ok ()) := by
  let x : Rejection.Fresh h extended.capability :=
    ⟨r,graphRecord,closure r graphRecord true,promise r,fn,live,pending⟩
  obtain ⟨after,all⟩ := Rejection.graph r {} {} none .undefined queued ref rfl rfl active rfl x
  have eq := ((all r).1.execution.unique (Mixed.failChild r b h queued ref active fn live pending)).1
  rw [eq]
  exact (all realm).1.execution

theorem failExtra (h : Heap) (queued : h.dynamicRequests[0]? = some (dynamic r))
    (unseen : h.importHistory (.realm r.identity) = {})
    (fn : h.objects dynamicCap.reject = some (closure r dynamicRecord true))
    (live : h.promiseRecords dynamicRecord = some (.once (some dynamicCap.promise)))
    (pending : h.objects dynamicCap.promise = some (promise r)) :
    Determined (ecmaDispatch r) h (finishDynamicImport realm 0 (.error .undefined))
      (failDynamic r h) (.ok ()) := by
  let x : Rejection.Fresh h dynamicCap :=
    ⟨r,dynamicRecord,closure r dynamicRecord true,promise r,fn,live,pending⟩
  have ready : Rejection.Open h asyncRequest (.realm r.identity)
      (Rejection.failedImport h (.realm r.identity) asyncRequest) := .realm (by rw [unseen];rfl)
  obtain ⟨after,all⟩ := Rejection.dynamic r {} {} none .undefined queued ready x
  have eq := ((all r).1.execution.unique (Mixed.failExtra r h queued unseen fn live pending)).1
  rw [eq]
  exact (all realm).1.execution

end Ecma262.Runtime.ImportSchedule.Mixed.Exact
