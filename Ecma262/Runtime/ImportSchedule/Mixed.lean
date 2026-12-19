module

public import Ecma262.Runtime.ImportSchedule.Machine
public import Ecma262.Runtime.FunctionExecution

@[expose] public section

namespace Ecma262.Runtime.ImportSchedule.Mixed
open Grammar

/- A concrete host with two scheduled imports. The entry requests a child
which requests an unavailable module. A concurrent import() also fails.
This example starts with allocated module records and promise capabilities.
Both rejection calls execute their real built-ins under ecmaDispatch. -/

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def entry : ModuleId := ⟨0⟩
def child : ModuleId := ⟨1⟩
def dependency : ModuleRequest := ⟨lit "./child",[]⟩
def missing : ModuleRequest := ⟨lit "./missing",[]⟩
def asyncRequest : ModuleRequest := ⟨lit "./extra",[]⟩
def graphCap : PromiseCapability := ⟨⟨1000⟩,⟨1001⟩,⟨1002⟩⟩
def dynamicCap : PromiseCapability := ⟨⟨1003⟩,⟨1004⟩,⟨1005⟩⟩
def graphRecord : RecordId := ⟨0⟩
def dynamicRecord : RecordId := ⟨1⟩

def resolve : Resolver := fun _ ref req _ =>
  if ref = .module entry && moduleRequestsEqual req dependency then .ok child else .error .undefined

def promise (r : Realm) : Cell :=
  {base := Ordinary.create (some r.promiseProto),promise := some {}}

def closure (r : Realm) (recId : RecordId) (reject : Bool) : Cell :=
  builtinCell r (.promiseClosure (.resolve recId reject)) (some r.functionProto)

def settle (r : Realm) (h : Heap) (cap : PromiseCapability) (id : RecordId) : Heap :=
  let consumed := {h with promiseRecords := fun j => if j = id then some (.once none) else h.promiseRecords j}
  let rejected := consumed.set cap.promise
    {promise r with promise := some {state := .rejected .undefined}}
  {rejected with rejectionEvents := h.rejectionEvents ++ [(cap.promise,false)]}

theorem rejection (r : Realm) (h : Heap) (cap : PromiseCapability) (id : RecordId)
    (fn : h.objects cap.reject = some (closure r id true))
    (live : h.promiseRecords id = some (.once (some cap.promise)))
    (pending : h.objects cap.promise = some (promise r)) :
    Executes (ecmaDispatch r) h (.invoke cap.reject (.call .undefined [.undefined]))
      (settle r h cap id) (.ok .undefined) := by
  refine .invoke fn (body := withContext {realm := r,function := some cap.reject}
    (exposeThrow r (promiseResolvingFunction r id true .undefined))) rfl ?_
  exact .step .contexts (.step .replaceContexts (.step (.readRecord live)
    (.step (.writeRecord live) (.step (.read pending) (.step .resolve
      (.step (.write pending) (.step .trackRejection (.step .replaceContexts .done))))))))

/-- The loader only reads the request lists and cache fields of these
source records. Their syntax trees are arbitrary and never evaluated. -/
def source (r : Realm) (tree : Node) (q : ModuleRequest) : ModuleRecord :=
  {realm := r,code := .source tree {requests := [q]} false}

def initialState : GraphLoadingState := {capability := graphCap,hostDefined := some 7}

def allocated (r : Realm) (a b : Node) : Heap where
  envs := fun _ => none
  objects := fun o =>
    if o = graphCap.promise || o = dynamicCap.promise then some (promise r)
    else if o = graphCap.resolve then some (closure r graphRecord false)
    else if o = graphCap.reject then some (closure r graphRecord true)
    else if o = dynamicCap.resolve then some (closure r dynamicRecord false)
    else if o = dynamicCap.reject then some (closure r dynamicRecord true)
    else none
  promiseRecords := fun j =>
    if j = graphRecord then some (.once (some graphCap.promise))
    else if j = dynamicRecord then some (.once (some dynamicCap.promise)) else none
  modules := fun m =>
    if m = entry then some (source r a dependency)
    else if m = child then some (source r b missing) else none
  loadingStates := fun i => if i = 0 then some initialState else none

def first : LoadRequest := ⟨entry,dependency,0,some 7⟩
def second : LoadRequest := ⟨child,missing,0,some 7⟩
def dynamic (r : Realm) : DynamicLoadRequest := ⟨.realm r.identity,asyncRequest,dynamicCap⟩
def waiting : GraphLoadingState := {initialState with visited := [entry]}
def extended : GraphLoadingState := {waiting with visited := [entry,child]}

variable (r : Realm) (a b : Node)

def started : Heap :=
  let h := (allocated r a b).setLoadingState 0 {waiting with pendingModulesCount := 2}
  (h.enqueueGraph first).setLoadingState 0 waiting

def issued : Heap := (started r a b).enqueueDynamic (dynamic r)

theorem issue :
    Runs (ecmaDispatch r) (allocated r a b)
      (innerModuleLoading r 0 entry graphModuleLoader) (started r a b) (.ok ()) ∧
    Runs (ecmaDispatch r) (started r a b)
      (DynamicImport.load r (.realm r.identity) asyncRequest dynamicCap) (issued r a b) (.ok ()) := by
  constructor
  · refine .loop ?_ .done
    refine .more (.step (.readLoadingState rfl) (.step (.readModule rfl)
      (.step (.writeLoadingState rfl) .done))) ?_
    refine .more (.step (.readLoadingState rfl) (.step .supportedAttributes
      (.step (.readModule rfl) (.step (.hostLoadImportedModule .done)
        (.step .requestModule .done))))) ?_
    refine .more (.step (.readLoadingState rfl) (.step (.writeLoadingState rfl) .done)) ?_
    exact .stop .done
  · exact .step (.hostLoadImportedModule .done) (.step .requestDynamic .done)

def appendChild (h : Heap) : Heap :=
  let recorded := {h with loadRequests := h.loadRequests.eraseIdx 0}.setModule entry
    {source r a dependency with loaded := [⟨dependency,child⟩]}
  let entered := recorded.setLoadingState 0 {extended with pendingModulesCount := 2}
  (entered.enqueueGraph second).setLoadingState 0 extended

theorem loadChild (h : Heap) (queued : h.loadRequests[0]? = some first)
    (ref : h.modules entry = some (source r a dependency))
    (target : h.modules child = some (source r b missing))
    (active : h.loadingStates 0 = some waiting) :
    Runs (ecmaDispatch r) h (finishLoadingImportedModule r 0 (.ok child))
      (appendChild r a h) (.ok ()) := by
  refine .step (.takeRequest queued) (.step (.readModule target)
    (.step (.readModule ref) (.step (.writeModule ref) ?_)))
  refine .loop ?_ .done
  refine .more (.step (.readLoadingState active) .done) ?_
  refine .more (.step (.readLoadingState active) (.step (.readModule target)
    (.step (.writeLoadingState active) .done))) ?_
  refine .more (.step (.readLoadingState rfl) (.step .supportedAttributes
    (.step (.readModule target) (.step (.hostLoadImportedModule .done)
      (.step .requestModule .done))))) ?_
  refine .more (.step (.readLoadingState rfl) (.step (.writeLoadingState rfl) .done)) ?_
  exact .stop .done

def failGraph (h : Heap) : Heap :=
  let recorded := {h with loadRequests := h.loadRequests.eraseIdx 0}.setModule child
    {source r b missing with failedRequests := [missing]}
  settle r (recorded.setLoadingState 0 {extended with isLoading := false}) graphCap graphRecord

theorem failChild (h : Heap) (queued : h.loadRequests[0]? = some second)
    (ref : h.modules child = some (source r b missing))
    (active : h.loadingStates 0 = some extended)
    (fn : h.objects graphCap.reject = some (closure r graphRecord true))
    (live : h.promiseRecords graphRecord = some (.once (some graphCap.promise)))
    (pending : h.objects graphCap.promise = some (promise r)) :
    Runs (ecmaDispatch r) h (finishLoadingImportedModule r 0 (.error .undefined))
      (failGraph r b h) (.ok ()) := by
  refine .step (.takeRequest queued) (.step (.readModule ref) (.step (.writeModule ref) ?_))
  refine .loop (.stop (.step (.readLoadingState active) (.step (.writeLoadingState active)
    ?_))) .done
  refine .step (.read fn) ?_
  exact .step (rejection r _ graphCap graphRecord fn live pending) .done

def failDynamic (h : Heap) : Heap :=
  let recorded := {h with
    dynamicRequests := h.dynamicRequests.eraseIdx 0
    importHistory := fun j => if j = .realm r.identity then ⟨[],[asyncRequest]⟩ else h.importHistory j}
  settle r recorded dynamicCap dynamicRecord

theorem failExtra (h : Heap) (queued : h.dynamicRequests[0]? = some (dynamic r))
    (unseen : h.importHistory (.realm r.identity) = {})
    (fn : h.objects dynamicCap.reject = some (closure r dynamicRecord true))
    (live : h.promiseRecords dynamicRecord = some (.once (some dynamicCap.promise)))
    (pending : h.objects dynamicCap.promise = some (promise r)) :
    Runs (ecmaDispatch r) h (finishDynamicImport r 0 (.error .undefined))
      (failDynamic r h) (.ok ()) := by
  refine .step (.takeDynamicRequest queued) (.step .readImportHistory ?_)
  simp only [Program.bind,dynamic,unseen]
  refine .step .writeImportHistory ?_
  refine .step (.read fn) ?_
  exact .step (rejection r _ dynamicCap dynamicRecord fn live pending) .done

end Ecma262.Runtime.ImportSchedule.Mixed
