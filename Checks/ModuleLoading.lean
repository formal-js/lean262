import Ecma262.Runtime.ModuleLoading

namespace Checks.ModuleLoading
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.ModuleLoading

set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

def entry : ModuleId := ⟨0⟩
def other : ModuleId := ⟨1⟩
def req : ModuleRequest := ⟨lit "./self",[]⟩
def json : ImportAttribute := ⟨lit "type",lit "json"⟩
def extra : ImportAttribute := ⟨lit "format",lit "test"⟩
def x : ModuleRequest := ⟨lit "./x",[json,extra]⟩
def y : ModuleRequest := ⟨lit "./x",[extra,json]⟩

theorem attribute_order :
    jsonRequest y = true ∧
    recordCompletion [⟨x,entry⟩] [] y (.ok entry) = some ([⟨x,entry⟩],[]) ∧
    recordCompletion [⟨x,entry⟩] [] y (.ok other) = none ∧
    recordCompletion [⟨x,entry⟩] [] y (.error .undefined) = none ∧
    recordCompletion [] [x] y (.ok entry) = none ∧
    recordCompletion [] [x] y (.error .undefined) = some ([],[x]) := by decide

theorem stable_identity (xs : List LoadedModuleRequest) (failures : List ModuleRequest)
    (q : ModuleRequest) (old new : ModuleId) (found : target? xs q = some old)
    (success : (recordCompletion xs failures q (.ok new)).isSome) : old = new := by
  by_cases ne : old = new
  · exact ne
  simp [recordCompletion,found,ne] at success

theorem no_cached_throw (xs : List LoadedModuleRequest) (failures : List ModuleRequest)
    (q : ModuleRequest) (old : ModuleId) (found : target? xs q = some old) (reason : Value) :
    recordCompletion xs failures q (.error reason) = none := by
  simp [recordCompletion,found]

theorem expansion_accounting (s : GraphLoadingState) (m : ModuleId)
    (qs : List ModuleRequest) (rest : Work) :
    (visit s m qs).pendingModulesCount + (Frame.enter m :: rest).length =
      s.pendingModulesCount + (expand m qs rest).length ∧
    (visit s m qs).visited = s.visited ++ [m] := by
  simp [visit,expand,Nat.add_assoc]

variable (r : Realm) (cap : PromiseCapability) (h : Heap) (δ : Dispatch)

def source (r : Realm) (q : ModuleRequest) : ModuleRecord :=
  {realm := r,code := .source (.terminal []) {requests := [q]} false}

def first (cap : PromiseCapability) : GraphLoadingState :=
  {capability := cap,hostDefined := some 23}

def start (r : Realm) (cap : PromiseCapability) (h : Heap) (q : ModuleRequest) :=
  (h.setModule entry (source r q)).setLoadingState 0 (first cap)

def pending : LoadRequest := ⟨entry,req,0,some 23⟩

def scheduled (r : Realm) (cap : PromiseCapability) (h : Heap) :=
  let seen := visit (first cap) entry [req]
  let entered := (start r cap h req).setLoadingState 0 seen
  let issued := entered.enqueueGraph pending
  issued.setLoadingState 0 {seen with pendingModulesCount := 1}

/-- After returning from the root, the queued request contributes exactly
one pending module. No callable or promise is needed until the graph settles. -/
theorem deferred :
    Runs δ (start r cap h req) (innerModuleLoading r 0 entry)
      (scheduled r cap h) (.ok ()) := by
  refine .loop ?_ .done
  refine .more (.step (.readLoadingState rfl) (.step (.readModule rfl)
    (.step (.writeLoadingState rfl) .done))) ?_
  refine .more (.step (.readLoadingState rfl) (.step .supportedAttributes
    (.step (.readModule rfl) (.step .requestModule .done)))) ?_
  refine .more (.step (.readLoadingState rfl) (.step (.writeLoadingState rfl) .done)) ?_
  exact .stop .done

def sync : ModuleLoader := fun _ _ _ => return some (.ok entry)

def cached (r : Realm) := {source r req with loaded := [⟨req,entry⟩]}

def cycleClosed (r : Realm) (cap : PromiseCapability) (h : Heap) :=
  let seen := visit (first cap) entry [req]
  let entered := (start r cap h req).setLoadingState 0 seen
  let loaded := entered.setModule entry (cached r)
  let returned := loaded.setLoadingState 0 {seen with pendingModulesCount := 1}
  let closed := returned.setLoadingState 0 {seen with isLoading := false, pendingModulesCount := 0}
  closed.setModule entry {cached r with status := .unlinked}

/-- Re-entry for a synchronous self-import sees the visited entry. Both
nested and outer returns count down before the single resolve call. -/
theorem synchronous_cycle (after : Heap)
    (fn : h.objects cap.resolve = some {base := Ordinary.create none,callable := true})
    (resolved : Executes δ (cycleClosed r cap h)
      (.invoke cap.resolve (.call .undefined [.undefined])) after (.ok .undefined)) :
    Runs δ (start r cap h req) (innerModuleLoading r 0 entry sync) after (.ok ()) := by
  refine .loop ?_ .done
  refine .more (.step (.readLoadingState rfl) (.step (.readModule rfl)
    (.step (.writeLoadingState rfl) .done))) ?_
  refine .more (.step (.readLoadingState rfl) (.step .supportedAttributes
    (.step (.readModule rfl) (.step (.readModule rfl) (.step (.readModule rfl)
      (.step (.writeModule rfl) .done)))))) ?_
  refine .more (.step (.readLoadingState rfl) .done) ?_
  refine .more (.step (.readLoadingState rfl) (.step (.readModule rfl) .done)) ?_
  refine .more (.step (.readLoadingState rfl) (.step (.writeLoadingState rfl) .done)) ?_
  refine .stop (.step (.readLoadingState rfl) (.step (.writeLoadingState rfl)
    (.step (.readModule rfl) (.step (.writeModule rfl) ?_))))
  exact .step (.read fn) (.step resolved .done)

/-- Once a graph is closed, even a different completion cannot re-settle it. -/
theorem closed (id : Nat) (s : GraphLoadingState) (result : ModuleCompletion)
    (found : h.loadingStates id = some {s with isLoading := false}) :
    Runs δ h (continueModuleLoading r id result) h (.ok ()) :=
  .loop (.stop (.step (.readLoadingState found) .done)) .done

def late (r : Realm) (cap : PromiseCapability) (h : Heap) :=
  let seen := {visit (first cap) entry [req] with isLoading := false}
  let stopped := (scheduled r cap h).setLoadingState 0 seen
  {stopped with loadRequests := pending :: h.loadRequests}

/-- The queued completion first updates the cache, then finds the graph
closed. No second call to either resolving function is possible here. -/
theorem late_success :
    Runs δ (late r cap h) (finishLoadingImportedModule r 0 (.ok entry))
      ({late r cap h with loadRequests := h.loadRequests}.setModule entry (cached r)) (.ok ()) := by
  refine .step (.takeRequest rfl) (.step (.readModule rfl) (.step (.readModule rfl)
    (.step (.writeModule rfl) ?_)))
  exact .loop (.stop (.step (.readLoadingState rfl) .done)) .done

def unsupported (r : Realm) (cap : PromiseCapability) (h : Heap) (err : ObjectId) :=
  let seen := visit (first cap) entry [x]
  let entered := (start r cap h x).setLoadingState 0 seen
  let created := entered.set err (errorCell (r.errorProto (.native .syntaxError)))
  created.setLoadingState 0 {seen with isLoading := false}

/-- An unsupported key allocates SyntaxError and rejects before consulting
the host loader, even when the loader would immediately succeed. -/
theorem unsupported_key (err : ObjectId) (after : Heap)
    (fresh : h.objects err = none)
    (fn : h.objects cap.reject = some {base := Ordinary.create none,callable := true})
    (rejected : Executes {δ with host := {}} (unsupported r cap h err)
      (.invoke cap.reject (.call .undefined [.object err])) after (.ok .undefined)) :
    Runs {δ with host := {}} (start r cap h x) (innerModuleLoading r 0 entry sync)
      after (.ok ()) := by
  have ne : cap.reject ≠ err := by
    intro eq
    rw [eq,fresh] at fn
    contradiction
  have callable : (unsupported r cap h err).objects cap.reject =
      some {base := Ordinary.create none,callable := true} := by
    simp [unsupported,Heap.setLoadingState,Heap.set,ne,start,Heap.setModule,fn]
  refine .loop ?_ .done
  refine .more (.step (.readLoadingState rfl) (.step (.readModule rfl)
    (.step (.writeLoadingState rfl) .done))) ?_
  refine .more (.step (.readLoadingState rfl) (.step .supportedAttributes
    (.step (.alloc fresh) .done))) ?_
  exact .stop (.step (.readLoadingState rfl) (.step (.writeLoadingState rfl)
    (.step (.read callable) (.step rejected .done))))

/-- Projection used to invert indexed command executions. -/
private def readOrResolve {α : Type} (input output : Heap) (cmd : Command α)
    (result : Outcome α) : Prop :=
  match cmd with
  | .readModule m => ∃ z, input.modules m = some z ∧ output = input ∧ result = .ok z
  | .resolve x => x.isSome
  | _ => True

private theorem observed {α : Type} {input output : Heap} {cmd : Command α}
    {result : Outcome α} (run : Executes δ input cmd output result) :
    readOrResolve input output cmd result := by
  cases run <;> try trivial
  case readModule found => exact ⟨_,found,rfl,rfl⟩

/-- The JSON marker is needed even when the proposed module exists. -/
theorem reject_unmarked_json (result : Outcome Unit) (after : Heap)
    (loaded : h.modules other = some (source r req)) :
    ¬ Runs δ h (checkModuleCompletion entry y (.ok other)) after result := by
  intro bad
  cases bad with
  | step cmd tail =>
    obtain ⟨record,actual,rfl,rfl⟩ := observed δ cmd
    rw [loaded] at actual
    cases actual
    cases tail with
    | step impossible _ =>
      have bad := observed δ impossible
      change false = true at bad
      contradiction

end Checks.ModuleLoading
