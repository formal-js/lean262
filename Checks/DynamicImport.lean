import Ecma262.Runtime.DynamicImport
import Ecma262.Runtime.Laws

namespace Checks.DynamicImport
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.DynamicImport

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable (r : Realm) (δ : Dispatch) (h : Heap) (cap : PromiseCapability) (m : ModuleId)
  {h₁ h₂ h₃ : Heap} {reason : Value}

def req : ModuleRequest := ⟨lit "./name",[]⟩
def fn : Cell := {base := Ordinary.create none, callable := true}

theorem provenance :
    referrer r [] = .realm r.identity ∧
    referrer r [{realm := r},{realm := r,origin := some (.script r.identity)}] =
      .script r.identity ∧
    referrer r [{realm := r,origin := some (.module m)},
      {realm := r,origin := some (.script r.identity)}] = .module m ∧
    ImportReferrer.script r.identity ≠ .realm r.identity := by
  exact ⟨rfl,rfl,rfl,by simp⟩

theorem argument_throws_before_capability (e : Abrupt) (options : Evaluation) :
    Runs δ h (evaluateImportCall r (.fail e) (some options)) h (.error e) :=
  .step .contexts .done

/-- Even ToString of a Symbol has not happened if options evaluation throws. -/
theorem options_throws_before_coercion (e : Abrupt) (s : SymbolId) :
    Runs δ h (evaluateImportCall r (.done (.value (.symbol s))) (some (.fail e)))
      h (.error e) :=
  .step .contexts .done

theorem missing_options : attributes r .undefined = .done [] ∧
    attributes r .null = .raise .typeError := ⟨rfl,rfl⟩

theorem getter_abrupt (opts : ObjectId)
    (lookup : Executes δ h (.invoke opts (.get (key "with") (.object opts))) h₁
      (.error (.thrown reason))) :
    Runs δ h (attributes r (.object opts)) h₁ (.error (.thrown reason)) :=
  .step lookup .done

theorem empty_options (opts : ObjectId)
    (lookup : Executes δ h (.invoke opts (.get (key "with") (.object opts))) h₁
      (.ok .undefined)) :
    Runs δ h (attributes r (.object opts)) h₁ (.ok []) := by
  refine .step lookup (.step .supportedAttributes ?_)
  simp [Program.bind,sortAttributes,allImportAttributesSupported]
  exact .done

def supported (δ : Dispatch) : Dispatch :=
  {δ with host := {importAttributes := {supported := [lit "a",lit "z"]}}}

theorem nonstring_attribute (pair : ObjectId)
    (name : Executes δ h (.invoke pair (.get (key "0") (.object pair))) h (.ok (.string (lit "a"))))
    (value : Executes δ h (.invoke pair (.get (key "1") (.object pair))) h (.ok .undefined)) :
    Runs δ h (attributesFromEntries [.object pair]) h (.error (.fault .typeError)) :=
  .step name (.step value .done)

theorem sorted_after_enumeration (opts attrs first second : ObjectId)
    (withObj : Executes (supported δ) h (.invoke opts (.get (key "with") (.object opts))) h₁
      (.ok (.object attrs)))
    (enumerated : Runs (supported δ) h₁ (enumerableOwnProperties r attrs .pair)
      h₂ (.ok [.object first,.object second]))
    (k₁ : Executes (supported δ) h₂ (.invoke first (.get (key "0") (.object first))) h₂
      (.ok (.string (lit "z"))))
    (v₁ : Executes (supported δ) h₂ (.invoke first (.get (key "1") (.object first))) h₂
      (.ok (.string (lit "1"))))
    (k₂ : Executes (supported δ) h₂ (.invoke second (.get (key "0") (.object second))) h₂
      (.ok (.string (lit "a"))))
    (v₂ : Executes (supported δ) h₂ (.invoke second (.get (key "1") (.object second))) h₂
      (.ok (.string (lit "2")))) :
    Runs (supported δ) h (attributes r (.object opts)) h₂
      (.ok [⟨lit "a",lit "2"⟩,⟨lit "z",lit "1"⟩]) := by
  refine .step withObj ?_
  refine Runs.bind_normal (p := enumerableOwnProperties r attrs .pair)
    (k := attributesFromEntries) enumerated ?_
  refine .step k₁ (.step v₁ (.step k₂ (.step v₂ (.step .supportedAttributes ?_))))
  simp [Program.bind,sortAttributes,allImportAttributesSupported,hostGetSupportedImportAttributes,supported]
  exact .done

/-- The promise exists before ToString, and the fresh TypeError is
delivered to its reject function. The import expression returns normally. -/
theorem symbol_rejects (s : SymbolId) (err : ObjectId)
    (created : Runs δ h (newIntrinsicCapability r) h₁ (.ok cap))
    (fresh : h₁.objects err = none)
    (callable : h₁.objects cap.reject = some fn)
    (rejected : Executes δ (h₁.set err (errorCell (r.errorProto (.native .typeError))))
      (.invoke cap.reject (.call .undefined [.object err])) h₂ (.ok .undefined)) :
    Runs δ h (evaluateImportCall r (.done (.value (.symbol s)))) h₂
      (.ok (.object cap.promise)) := by
  have ne : cap.reject ≠ err := by
    intro eq
    rw [eq,fresh] at callable
    contradiction
  have ready : (h₁.set err (errorCell (r.errorProto (.native .typeError)))).objects cap.reject =
      some fn := by simp [Heap.set,ne,callable]
  refine .step .contexts ?_
  refine Runs.bind_normal (p := newIntrinsicCapability r)
    (k := start r (referrer r h.contexts) (.symbol s) .undefined) created ?_
  exact .step (.alloc fresh) (.step (.read ready) (.step rejected .done))

def enqueued (r : Realm) (h before : Heap) (cap : PromiseCapability) :=
  before.enqueueDynamic ⟨referrer r h.contexts,req,cap⟩

/-- The fallback referrer is captured before argument evaluation. The
host sees the request and no promise payload or host-defined data. -/
theorem default_host_deferred
    (created : Runs {δ with host := {}} h (newIntrinsicCapability r) h₁ (.ok cap)) :
    Runs {δ with host := {}} h (evaluateImportCall r (.done (.value (.string req.specifier))))
      (enqueued r h h₁ cap) (.ok (.object cap.promise)) := by
  refine .step .contexts ?_
  refine Runs.bind_normal (p := newIntrinsicCapability r)
    (k := start r (referrer r h.contexts) (.string req.specifier) .undefined) created ?_
  exact .step (.hostLoadImportedModule .done) (.step .requestDynamic .done)

def fromScript (h : Heap) (cap : PromiseCapability) : Heap :=
  {h with dynamicRequests := [⟨.script 5,req,cap⟩], importHistory := fun _ => {}}

def failed (h : Heap) (cap : PromiseCapability) : Heap :=
  {fromScript h cap with
    dynamicRequests := []
    importHistory := fun k => if k = .script 5 then ⟨[],[req]⟩ else {}}

theorem finish_rejects
    (callable : h.objects cap.reject = some fn)
    (rejected : Executes δ (failed h cap)
      (.invoke cap.reject (.call .undefined [reason])) h₂ (.ok .undefined)) :
    Runs δ (fromScript h cap) (finishDynamicImport r 0 (.error reason)) h₂ (.ok ()) := by
  exact .step (.takeDynamicRequest rfl) (.step .readImportHistory (.step .writeImportHistory
    (.step (.read callable) (.step rejected .done))))

/-- A failed Link prevents Evaluate and reuses the original throw. -/
theorem failed_link (evaluate : Realm → ModuleId → Program ObjectId)
    (onRejected : ObjectId) (callable : h.objects cap.reject = some fn)
    (rejected : Executes δ h (.invoke cap.reject (.call .undefined [reason])) h₂
      (.ok .undefined)) :
    Runs δ h (dynamicImportClosure r (fun _ => .fail (.thrown reason)) evaluate
      (.linkAndEvaluate m cap onRejected) []) h₂ (.ok .undefined) :=
  .step (.read callable) (.step rejected .done)

theorem namespace_fulfillment (link : ModuleId → Program Unit)
    (evaluate : Realm → ModuleId → Program ObjectId) (ns : ObjectId)
    (namespaceReady : Executes δ h (.moduleNamespace m) h (.ok (some ns)))
    (callable : h.objects cap.resolve = some fn)
    (resolved : Executes δ h (.invoke cap.resolve (.call .undefined [.object ns])) h₁
      (.ok .undefined)) :
    Runs δ h (dynamicImportClosure r link evaluate (.fulfilled m cap) []) h₁ (.ok .undefined) :=
  .step namespaceReady (.step (.read callable) (.step resolved .done))

def source (r : Realm) (tree : Node) : ModuleRecord :=
  {realm := r,code := .source tree {} false}

def active (r : Realm) (m : ModuleId) (h : Heap) :=
  {h with contexts := [{realm := r,origin := some (.module m)}]}

def metaCell : Cell := {base := Ordinary.create none}

theorem default_meta (tree : Node) (obj : ObjectId)
    (record : h.modules m = some (source r tree)) (fresh : h.objects obj = none) :
    Runs {δ with host := {}} (active r m h) (evaluateImportMeta r)
      (((active r m h).set obj metaCell).setModule m {source r tree with importMeta := some obj})
      (.ok (.object obj)) := by
  exact .step .contexts (.step (.readModule record) (.step (.alloc fresh)
    (.step (.getImportMetaProperties .done) (.step (.finalizeImportMeta .done)
      (.step (.readModule record) (.step (.writeModule record) .done))))))

/-- No host hooks are invoked on subsequent reads, even with a different
host implementation and no precondition on either hook. -/
theorem cached_meta (tree : Node) (obj : ObjectId)
    (record : h.modules m = some {source r tree with importMeta := some obj}) :
    Runs δ (active r m h) (evaluateImportMeta r) (active r m h) (.ok (.object obj)) :=
  .step .contexts (.step (.readModule record) .done)

def urlDispatch (δ : Dispatch) (url : Value) : Dispatch :=
  {δ with host := {getImportMetaProperties := fun _ => pure [(key "url",url)],
                   finalizeImportMeta := fun o _ => do
                     let _ ← get o (key "url")}}

theorem initialized_before_finalization (tree : Node) (obj : ObjectId) (url : Value)
    (record : h.modules m = some (source r tree)) (fresh : h.objects obj = none)
    (created : Executes (urlDispatch δ url) ((active r m h).set obj metaCell)
      (.invoke obj (.defineOwn (key "url") (dataDescriptor url))) h₁ (.ok true))
    (visible : Executes (urlDispatch δ url) h₁
      (.invoke obj (.get (key "url") (.object obj))) h₂ (.ok url))
    (preserved : h₂.modules m = some (source r tree)) :
    Runs (urlDispatch δ url) (active r m h) (evaluateImportMeta r)
      (h₂.setModule m {source r tree with importMeta := some obj}) (.ok (.object obj)) := by
  refine .step .contexts (.step (.readModule record) (.step (.alloc fresh)
    (.step (.getImportMetaProperties .done) (.step created ?_))))
  exact .step (.finalizeImportMeta (.step visible .done))
    (.step (.readModule preserved) (.step (.writeModule preserved) .done))

theorem graph_history_shared (q : ModuleRequest) (answer : ModuleCompletion) :
    checkCompletion (.module m) q answer = checkModuleCompletion m q answer := by rfl

open ImportSchedule

def completeOutOfOrder : Nat → Option Position
  | 0 => some (.dynamic 0)
  | 1 => some (.graph 0)
  | 2 => some (.dynamic 0)
  | _ => none

theorem callback_index_moves :
    Completed completeOutOfOrder 0 (.dynamic 1) := by
  exact .later (by decide) (.later (by decide) (.now rfl))

theorem no_callback_starvation (heaps : Nat → Heap)
    (pending : Position.present (heaps 0) (.dynamic 0)) :
    ¬ Contract δ heaps (fun _ => none) := by
  intro valid
  have never : ∀ n p, ¬ Completed (fun _ => none) n p := by
    intro n p done
    induction done with
    | now eq => contradiction
    | later _ _ ih => exact ih
  exact never 0 _ (valid.eventual 0 _ pending)

end Checks.DynamicImport
