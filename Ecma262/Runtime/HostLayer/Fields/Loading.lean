module

public import Ecma262.Runtime.EnvironmentRecords.Effects
public import Ecma262.Runtime.HostLayer.Fields.Records

@[expose] public section

namespace Ecma262.Runtime.HostLayer.Fields
open Grammar SourceSuccess

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {h f mid : Heap} {r : Realm} {id : Nat} {m : ModuleId}
    {token : Option Nat} {x : ModuleRecord} {s : GraphLoadingState} {req : ModuleRequest}
    {result : ModuleCompletion} {rest : ModuleLoading.Work}

theorem check_target (done : Runs δ h (checkImportTarget req result) f (.ok ())) :
    f = h := by
  cases result with
  | error => cases done; rfl
  | ok m =>
    unfold checkImportTarget at done
    obtain ⟨_,_,read,tail⟩ := bind_ok done
    obtain ⟨_,_,rfl,_⟩ := store read
    split at tail
    · exact (EnvironmentRecords.no_required tail).elim
    · cases tail; rfl

/-- A successful or failed import is recorded in the cache on the
referrer, leaving its host-defined data untouched. This statement also
covers late asynchronous deliveries after a graph has been rejected. -/
theorem recorded (done : Runs δ h (checkModuleCompletion m req result) f (.ok ())) :
    ∃ src loaded failed, h.modules m = some src ∧ src.cyclic = true ∧
      ModuleLoading.recordCompletion src.loaded src.failedRequests req result =
        some (loaded,failed) ∧
      f = h.setModule m {src with loaded,failedRequests := failed} ∧
      (f.modules m).map ModuleRecord.hostDefined = some src.hostDefined ∧
      f.loadingStates = h.loadingStates := by
  unfold checkModuleCompletion at done
  obtain ⟨after,_,ok,next⟩ := bind_ok done
  have eq := check_target ok
  subst after
  obtain ⟨_,src,read,tail⟩ := bind_ok next
  obtain ⟨_,live,rfl,same⟩ := store read
  cases same
  cases yes : src.cyclic <;> simp only [yes,↓reduceIte] at tail
  · exact (EnvironmentRecords.no_required tail).elim
  split at tail
  · rename_i loaded failed accepted
    obtain ⟨_,eq,_⟩ := store tail
    exact ⟨src,loaded,failed,live,yes,accepted,eq,by rw [eq]; simp [Heap.setModule],by rw [eq]; rfl⟩
  · exact (EnvironmentRecords.no_required tail).elim

/-- LoadRequestedModules takes separate host data. Successful execution
on a cyclic module necessarily creates this state before the traversal. -/
theorem started {promise : ObjectId} {loader : ModuleLoader} (live : h.modules m = some x)
    (cyclic : x.cyclic = true)
    (done : Runs δ h (loadRequestedModules r m token loader) f (.ok promise)) :
    ∃ before cap i, Runs δ h (newIntrinsicCapability r) before (.ok cap) ∧
      before.loadingStates i = none ∧ promise = cap.promise ∧
      Runs δ (before.setLoadingState i {capability := cap,hostDefined := token})
        (innerModuleLoading r i m loader) f (.ok ()) := by
  unfold loadRequestedModules at done
  obtain ⟨_,_,read,tail⟩ := bind_ok done
  obtain ⟨_,found,rfl,same⟩ := store read
  cases same
  rw [live] at found
  cases found
  simp only [cyclic] at tail
  obtain ⟨_,cap,created,tail⟩ := bind_ok tail
  obtain ⟨_,_,allocated,tail⟩ := bind_ok tail
  obtain ⟨_,fresh,rfl,eq⟩ := store allocated
  cases eq
  obtain ⟨_,_,run,last⟩ := bind_ok tail
  cases last
  exact ⟨_,_,_,created,fresh,rfl,run⟩

theorem entered (id : Nat) (rest : ModuleLoading.Work) (live : h.modules m = some x)
    (loading : h.loadingStates id = some s)
    (first : x.cyclic && x.status == .new && !s.visited.contains m) :
    let updated := ModuleLoading.visit s m x.requests
    let after := h.setLoadingState id updated
    Runs δ h (ModuleLoading.enter id s m rest) after
      (.ok (.inl (ModuleLoading.expand m x.requests rest))) ∧
    (after.loadingStates id).map GraphLoadingState.hostDefined = some s.hostDefined ∧
    after.modules m = some x := by
  intro updated after
  refine ⟨?_,by simp [after,Heap.setLoadingState,updated,ModuleLoading.visit],live⟩
  refine .step (.readModule live) ?_
  simp only [Program.bind,first,ite_true]
  exact .step (.writeLoadingState loading) .done

def LoadEffect (δ : Dispatch) (h f : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .hostLoadImportedModule ref req data, out =>
      ∃ answer, Runs δ h (δ.host.loadImportedModule ref req data) f (.ok answer) ∧ out = .ok answer
  | _, .supportedAttributes, out =>
      f = h ∧ out = .ok (hostGetSupportedImportAttributes δ.host.importAttributes)
  | _, .requestModule pending, out =>
      f = h.enqueueGraph pending ∧ out = .ok ()
  | _, _, _ => True

theorem effect {cmd : Command α} {answer : Outcome α} (step : Executes δ h cmd f answer) :
    LoadEffect δ h f cmd answer := by
  cases step <;> try exact True.intro
  case hostLoadImportedModule work => exact ⟨_,work,rfl⟩
  case supportedAttributes => exact ⟨rfl,rfl⟩
  case requestModule => exact ⟨rfl,rfl⟩

def pending (m : ModuleId) (req : ModuleRequest) (id : Nat) (s : GraphLoadingState) :
    LoadRequest := ⟨m,req,id,s.hostDefined⟩

def delivered (δ : Dispatch) (m : ModuleId) (req : ModuleRequest) (id : Nat) (s : GraphLoadingState)
    (rest : ModuleLoading.Work) (before after : Heap) (out : Outcome (ModuleLoading.Work ⊕ Unit)) :
    Option ModuleCompletion → Prop
  | none => after = before.enqueueGraph (pending m req id s) ∧
      out = .ok (.inl rest)
  | some reply =>
    Runs δ before (do return .inl (← ModuleLoading.finish (pending m req id s) reply rest)) after out

/-- For a supported request with no previously cached target, the
hook sees the graph's exact data. Both possible forms of delivery
retain the graph id. A deferred request also stores its data unchanged. -/
theorem forwarded {out : Outcome (ModuleLoading.Work ⊕ Unit)}
    (supported : allImportAttributesSupported
      (hostGetSupportedImportAttributes δ.host.importAttributes) req.attributes = true)
    (live : h.modules m = some x) (uncached : ModuleLoading.target? x.loaded req = none) :
    Runs δ h (ModuleLoading.request r graphModuleLoader id s m req rest) f out ↔
      ∃ after answer, Runs δ h (δ.host.loadImportedModule (.module m) req s.hostDefined)
        after (.ok answer) ∧ delivered δ m req id s rest after f out answer := by
  constructor
  · intro work
    cases work with
    | step cmd next =>
      obtain ⟨rfl,eq⟩ := effect cmd
      cases eq
      simp only [Program.bind,supported,ite_true] at next
      cases next with
      | step read next =>
        obtain ⟨_,seen,rfl,eq⟩ := storage read
        cases eq
        rw [live] at seen
        cases seen
        simp only [Program.bind,uncached] at next
        cases next with
        | step host next =>
          obtain ⟨answer,hook,eq⟩ := effect host
          cases eq
          refine ⟨_,answer,hook,?_⟩
          cases answer with
          | none =>
            cases next with
            | step enqueue tail =>
              obtain ⟨rfl,eq⟩ := effect enqueue
              cases eq
              cases tail
              exact ⟨rfl,rfl⟩
          | some reply => exact next
  · rintro ⟨_,answer,hook,endRun⟩
    refine .step .supportedAttributes ?_
    simp only [Program.bind,supported,ite_true]
    refine .step (.readModule live) ?_
    simp only [Program.bind,uncached]
    refine .step (.hostLoadImportedModule hook) ?_
    cases answer with
    | none =>
      obtain ⟨rfl,rfl⟩ := endRun
      exact .step .requestModule .done
    | some reply => exact endRun


theorem request_step {out : Outcome (ModuleLoading.Work ⊕ Unit)}
    (active : h.loadingStates id = some s) (busy : s.isLoading = true)
    (supported : allImportAttributesSupported
      (hostGetSupportedImportAttributes δ.host.importAttributes) req.attributes = true)
    (live : h.modules m = some x) (uncached : ModuleLoading.target? x.loaded req = none) :
    Runs δ h (ModuleLoading.step r graphModuleLoader id (.request m req :: rest)) f out ↔
      ∃ after answer, Runs δ h (δ.host.loadImportedModule (.module m) req s.hostDefined)
        after (.ok answer) ∧ delivered δ m req id s rest after f out answer := by
  rw [← forwarded (r := r) supported live uncached]
  constructor
  · intro work
    cases work with
    | step read tail =>
      obtain ⟨_,found,rfl,same⟩ := storage read
      cases same
      rw [active] at found
      cases found
      simp only [Program.bind,busy,ite_true] at tail
      exact tail
  · intro dispatch
    refine .step (.readLoadingState active) ?_
    simp only [Program.bind,busy,ite_true]
    exact dispatch

/-- Unlike graph loading, import() always passes the empty sentinel
regardless of the referrer's own record data. -/
theorem dynamic {src : ImportReferrer} {cap : PromiseCapability} {out : Outcome Unit} :
    let t : DynamicLoadRequest := ⟨src,req,cap⟩
    Runs δ h (DynamicImport.load r src req cap) f out ↔
      ∃ after answer, Runs δ h (δ.host.loadImportedModule src req none) after (.ok answer) ∧
        match answer with
        | none => Runs δ after (Program.issue (.requestDynamic t)) f out
        | some reply => Runs δ after (DynamicImport.finish r t reply) f out := by
  intro t
  constructor
  · intro work
    cases work with
    | step cmd next =>
      obtain ⟨answer,hook,same⟩ := effect cmd
      cases same
      refine ⟨_,_,hook,?_⟩
      cases answer <;> exact next
  · rintro ⟨_,answer,hook,done⟩
    refine .step (.hostLoadImportedModule hook) ?_
    cases answer <;> exact done

/-- Module cache writes use the supplied record's [[HostDefined]]
verbatim. State the precise condition on arbitrary low-level writers,
without assuming it of every host program. -/
theorem update {y : ModuleRecord} (old : h.modules m = some x)
    (done : Runs δ h (writeModule m y) f (.ok ())) :
    (f.modules m).map ModuleRecord.hostDefined = (h.modules m).map ModuleRecord.hostDefined ↔
      y.hostDefined = x.hostDefined := by
  obtain ⟨_,rfl,_⟩ := store done
  simp [Heap.setModule,old]

theorem cache_namespace (obj : ObjectId) (live : h.modules m = some x)
    (fresh : x.namespaceObject = none) :
    ∃ after, Runs δ h (Program.issue (.cacheNamespace m obj)) after (.ok ()) ∧
      after.modules m = some {x with namespaceObject := some obj} ∧
      (after.modules m).map ModuleRecord.hostDefined = some x.hostDefined :=
  ⟨_,.step (.cacheNamespace live fresh) .done,by simp [Heap.setModule],by simp [Heap.setModule]⟩

end Ecma262.Runtime.HostLayer.Fields
