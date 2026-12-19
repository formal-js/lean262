module

public import Ecma262.Runtime.ImportSchedule.Determined

@[expose] public section

namespace Ecma262.Runtime.ImportSchedule
open Grammar

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {h mid f : Heap} {x : α} {out : Outcome β} {p : Program α} {k : α → Program β}

theorem Determined.bind (first : Determined δ h p mid (.ok x))
    (tail : Determined δ mid (k x) f out) : Determined δ h (Program.bind p k) f out := by
  refine ⟨first.run.bind_normal tail.run,?_⟩
  intro _ _ run
  rcases Conventions.question_iff.mp run with ⟨_,_,actual,next⟩|⟨_,failed,_⟩
  · obtain ⟨rfl,eq⟩ := first.unique actual
    cases eq
    exact tail.unique next
  · cases (first.unique failed).2

namespace Rejection

/-- The reject property is a live ECMAScript resolving function and the
corresponding promise is fresh. Ordinary properties such as length and
name play no role and are left arbitrary. -/
structure Fresh (h : Heap) (cap : PromiseCapability) where
  realm : Realm
  id : RecordId
  fn : Cell
  target : Cell
  handler : h.objects cap.reject = some {fn with
    callable := true, realm := some realm, flavor := .builtin (.promiseClosure (.resolve id true))}
  unused : h.promiseRecords id = some (.once (some cap.promise))
  pending : h.objects cap.promise = some {target with promise := some {}}

variable {cap : PromiseCapability}

def Fresh.move (x : Fresh h cap) (f : Heap) (objs : f.objects = h.objects)
    (records : f.promiseRecords = h.promiseRecords) : Fresh f cap :=
  { x with handler := by rw [objs]; exact x.handler
           unused := by rw [records]; exact x.unused
           pending := by rw [objs]; exact x.pending }

def Fresh.result (x : Fresh h cap) (reason : Value) : Heap :=
  let used := {h with promiseRecords := fun i => if i = x.id then some (.once none) else h.promiseRecords i}
  let updated := used.set cap.promise {x.target with promise := some {state := .rejected reason}}
  {updated with rejectionEvents := h.rejectionEvents ++ [(cap.promise,false)]}

/-- No hook axioms: dispatch must enter the built-in's own realm, consume
the once record, reject the promise and restore the caller's stack. -/
theorem Fresh.invoke (x : Fresh h cap) (initial : Realm) (opts : ScriptSyntax.Options)
    (host : Host) (sortPolicy : Option Sort.Policy) (reason : Value) :
    Determined.Action (ecmaDispatch initial opts host sortPolicy) h
      (.invoke cap.reject (.call .undefined [reason])) (x.result reason) (.ok .undefined) := by
  refine .invoke x.handler (body := withContext {realm := x.realm,function := some cap.reject}
    (exposeThrow x.realm (promiseResolvingFunction x.realm x.id true reason))) rfl ?_
  exact .step .contexts (.step .replaceContexts (.step (.readRecord x.unused)
    (.step (.writeRecord x.unused) (.step (.read x.pending) (.step .resolve
      (.step (.write x.pending) (.step .trackRejection (.step .replaceContexts .done))))))))

variable (initial : Realm) (opts : ScriptSyntax.Options) (host : Host)
  (policy : Option Sort.Policy) (reason : Value)

theorem reject (x : Fresh h cap) :
    Determined (ecmaDispatch initial opts host policy) h (DynamicImport.reject cap reason)
      (x.result reason) (.ok ()) :=
  .step (.read x.handler) (.nestedStep (x.invoke initial opts host policy reason) .done)

def failedModule (h : Heap) (m : ModuleId) (src : ModuleRecord) (req : ModuleRequest) :=
  h.setModule m {src with failedRequests := addModuleRequest src.failedRequests req}

theorem record {m : ModuleId} {req : ModuleRequest} {src : ModuleRecord}
    (ref : h.modules m = some src) (cyclic : src.cyclic = true)
    (uncached : ModuleLoading.target? src.loaded req = none) :
    Determined δ h (checkModuleCompletion m req (.error reason))
      (failedModule h m src req) (.ok ()) := by
  refine .step (.readModule ref) ?_
  simp only [Program.bind,cyclic,ite_true,ModuleLoading.recordCompletion,uncached]
  exact .step (.writeModule ref) .done

def failedImport (h : Heap) (ref : ImportReferrer) (req : ModuleRequest) : Heap :=
  {h with importHistory := fun i => if i = ref then
    {(h.importHistory ref) with failed := addModuleRequest (h.importHistory ref).failed req}
    else h.importHistory i}

/-- An ECMAScript module shares history between import() and the graph
loader. A Script or Realm uses its other cache, keyed by record identity. -/
inductive Open (h : Heap) (req : ModuleRequest) : ImportReferrer → Heap → Prop where
  | module (ref : h.modules m = some src) (cyclic : src.cyclic = true)
      (uncached : ModuleLoading.target? src.loaded req = none) :
      Open h req (.module m) (failedModule h m src req)
  | script (uncached : ModuleLoading.target? (h.importHistory (.script s)).loaded req = none) :
      Open h req (.script s) (failedImport h (.script s) req)
  | realm (uncached : ModuleLoading.target? (h.importHistory (.realm r)).loaded req = none) :
      Open h req (.realm r) (failedImport h (.realm r) req)

variable {src : ImportReferrer} {req : ModuleRequest}

theorem checked (ready : Open h req src f) :
    Determined δ h (DynamicImport.checkCompletion src req (.error reason)) f (.ok ()) := by
  cases ready with
  | module ref cyclic miss => exact record reason ref cyclic miss
  | script miss | realm miss =>
    refine .step .readImportHistory ?_
    simp only [Program.bind,ModuleLoading.recordCompletion,miss]
    exact .step .writeImportHistory .done


/-- All executions agree on the exact queues. Existence, normalization
and the status of the rejected promise are certified at the same time. -/
structure Finished (δ : Dispatch) (h : Heap) (p : Program Unit) (f : Heap) (cap : PromiseCapability)
    (reason : Value) (graphs : List LoadRequest) (imports : List DynamicLoadRequest) : Prop where
  execution : Determined δ h p f (.ok ())
  graph : f.loadRequests = graphs
  dynamic : f.dynamicRequests = imports
  settled : (f.objects cap.promise).bind Cell.promise = some {state := .rejected reason}
  tracked : f.rejectionEvents = h.rejectionEvents ++ [(cap.promise,false)]

variable {i : Nat}

theorem dynamic {d : DynamicLoadRequest}
    (queued : h.dynamicRequests[i]? = some d)
    (ready : Open h d.request d.referrer f) (x : Fresh h d.capability) :
    ∃ final, ∀ caller : Realm, Finished (ecmaDispatch initial opts host policy) h
      (finishDynamicImport caller i (.error reason)) final d.capability reason h.loadRequests
      (h.dynamicRequests.eraseIdx i) ∧ final.modules = f.modules ∧
      final.importHistory = f.importHistory := by
  let taken := {h with dynamicRequests := h.dynamicRequests.eraseIdx i}
  let stored := {f with dynamicRequests := h.dynamicRequests.eraseIdx i}
  have opened : Open taken d.request d.referrer stored := by
    cases d with
    | mk ref req cap =>
      cases ready <;> constructor <;> assumption
  let next := x.move stored (by cases d; cases ready <;> rfl) (by cases d; cases ready <;> rfl)
  refine ⟨next.result reason,fun caller => ⟨⟨?_,?_,rfl,?_,?_⟩,rfl,rfl⟩⟩
  · refine .step (.takeDynamicRequest queued) ?_
    exact .bind (k := fun _ => continueDynamicImport caller d.capability (.error reason))
      (checked reason opened) (reject initial opts host policy reason next)
  · change f.loadRequests = h.loadRequests
    cases d; cases ready <;> rfl
  · simp [Fresh.result,Heap.set]
  · change f.rejectionEvents ++ _ = _
    cases d; cases ready <;> rfl

theorem graph {g : LoadRequest} {m : ModuleRecord} {s : GraphLoadingState}
    (queued : h.loadRequests[i]? = some g)
    (ref : h.modules g.referrer = some m) (cyclic : m.cyclic = true)
    (uncached : ModuleLoading.target? m.loaded g.request = none)
    (active : h.loadingStates g.state = some s) (openGraph : s.isLoading = true)
    (x : Fresh h s.capability) :
    ∃ final, ∀ caller : Realm, Finished (ecmaDispatch initial opts host policy) h
      (finishLoadingImportedModule caller i (.error reason)) final s.capability reason
      (h.loadRequests.eraseIdx i) h.dynamicRequests ∧
      final.loadingStates g.state = some {s with isLoading := false} ∧
      final.modules = (failedModule h g.referrer m g.request).modules ∧
      final.importHistory = h.importHistory := by
  let taken := {h with loadRequests := h.loadRequests.eraseIdx i}
  let stored := failedModule taken g.referrer m g.request
  let closed := stored.setLoadingState g.state {s with isLoading := false}
  let next := x.move closed rfl rfl
  refine ⟨next.result reason,fun caller => ⟨⟨?_,rfl,rfl,?_,rfl⟩,?_,rfl,rfl⟩⟩
  · refine .step (.takeRequest queued) ?_
    refine .bind (p := ModuleLoading.finish g (.error reason) [])
      (k := ModuleLoading.run caller graphModuleLoader g.state)
      (x := [.resume (.error reason)]) (mid := stored) ?_ ?_
    · exact .bind (k := fun _ => .done [ModuleLoading.Frame.resume (.error reason)])
        (record reason (h := taken) ref cyclic uncached) .done
    refine .loop (.stop (.step (.readLoadingState active) ?_)) .done
    simp only [Program.bind,openGraph,ite_true]
    refine .step (.writeLoadingState active) ?_
    refine .step (.read next.handler) ?_
    exact .nestedStep (next.invoke initial opts host policy reason) .done
  · simp [Fresh.result,Heap.set]
  · change closed.loadingStates g.state = _
    simp [closed,Heap.setLoadingState]

end Rejection
end Ecma262.Runtime.ImportSchedule
