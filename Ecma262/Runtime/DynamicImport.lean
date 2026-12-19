module

public import Ecma262.Runtime.ModuleLoading
public import Ecma262.Runtime.ModuleNamespace

@[expose] public section

namespace Ecma262.Runtime
open Grammar

namespace DynamicImport

def referrer (r : Realm) (contexts : ContextStack) : ImportReferrer :=
  match getActiveScriptOrModule contexts with
  | some (.script id) => .script id
  | some (.module id) => .module id
  | none => .realm r.identity

/-- For Script and Realm records [[LoadedModules]] is indexed by record
identity. A Module Record instead uses its own graph-loading cache. -/
def checkCompletion (src : ImportReferrer) (req : ModuleRequest)
    (result : ModuleCompletion) : Program Unit := do
  if let .module m := src then return ← checkModuleCompletion m req result
  checkImportTarget req result
  let history ← Program.issue (.readImportHistory src)
  let some (loaded,failed) :=
    ModuleLoading.recordCompletion history.loaded history.failed req result | required none
  Program.issue (.writeImportHistory src ⟨loaded,failed⟩)

def reject (cap : PromiseCapability) (reason : Value) : Program Unit := do
  let _ ← call (.object cap.reject) .undefined [reason]

def closure (r : Realm) (op : ImportClosure) : Program ObjectId :=
  let len := match op with | .reject _ => 1 | _ => 0
  createBuiltinFunction r (.importClosure op) len (.str JSString.empty)

end DynamicImport

/-- The link and evaluation operations are supplied by the module
implementation at built-in dispatch, avoiding a cycle through Script.
Both PromiseThen calls omit a result capability. -/
def dynamicImportClosure (r : Realm) (link : ModuleId → Program Unit)
    (evaluate : Realm → ModuleId → Program ObjectId) (op : ImportClosure)
    (args : List Value) : Program Value := do
  match op with
  | .reject cap =>
    DynamicImport.reject cap (argument args 0)
  | .linkAndEvaluate m cap onRejected =>
    match ← (link m).capture with
    | .error e => DynamicImport.reject cap (← thrownValue r e)
    | .ok () =>
      let promise ← evaluate r m
      let onFulfilled ← DynamicImport.closure r (.fulfilled m cap)
      let _ ← performPromiseThen r promise (.object onFulfilled) (.object onRejected)
  | .fulfilled m cap =>
    let ns ← getModuleNamespace r m
    let _ ← call (.object cap.resolve) .undefined [.object ns]
  return .undefined

def continueDynamicImport (r : Realm) (cap : PromiseCapability) (result : ModuleCompletion) :
    Program Unit := do
  match result with
  | .error reason => DynamicImport.reject cap reason
  | .ok m =>
    let promise ← loadRequestedModules r m
    let onRejected ← DynamicImport.closure r (.reject cap)
    let onFulfilled ← DynamicImport.closure r (.linkAndEvaluate m cap onRejected)
    let _ ← performPromiseThen r promise (.object onFulfilled) (.object onRejected)

def DynamicImport.finish (r : Realm) (pending : DynamicLoadRequest) (result : ModuleCompletion) :
    Program Unit := do
  DynamicImport.checkCompletion pending.referrer pending.request result
  continueDynamicImport r pending.capability result

/-- The deferred PromiseCapability case of FinishLoadingImportedModule. -/
def finishDynamicImport (r : Realm) (index : Nat) (result : ModuleCompletion) : Program Unit := do
  DynamicImport.finish r (← Program.issue (.takeDynamicRequest index)) result

namespace DynamicImport

def attributesFromEntries (entries : List Value) : Program (List ImportAttribute) := do
  let mut out := []
  for entry in entries do
    let .object pair := entry | required none
    let name ← get pair (key "0")
    let value ← get pair (key "1")
    if let .string k := name then
      let .string v := value | .raise .typeError
      out := out ++ [ImportAttribute.mk k v]
  unless allImportAttributesSupported (← Program.issue .supportedAttributes) out do
    return ← .raise .typeError
  return sortAttributes out

/-- EnumerableOwnProperties constructs every entry and invokes all the
getters before the first non-string value can cause rejection. -/
def attributes (r : Realm) (options : Value) : Program (List ImportAttribute) := do
  if options = .undefined then return []
  let .object obj := options | .raise .typeError
  match ← get obj (key "with") with
  | .undefined => attributesFromEntries []
  | .object a => attributesFromEntries (← enumerableOwnProperties r a .pair)
  | _ => .raise .typeError

def request (r : Realm) (specifier options : Value) : Program ModuleRequest := do
  let name ← interpret (toJSString r.options specifier)
  let attrs ← attributes r options
  return ⟨name,attrs⟩

def load (r : Realm) (src : ImportReferrer) (req : ModuleRequest)
    (cap : PromiseCapability) : Program Unit := do
  let pending : DynamicLoadRequest := ⟨src,req,cap⟩
  match ← hostLoadImportedModule src req none with
  | none => Program.issue (.requestDynamic pending)
  | some result => finish r pending result

def start (r : Realm) (src : ImportReferrer) (name opts : Value) (cap : PromiseCapability) :
    Program Value := do
  ifAbruptRejectPromise r cap (← (request r name opts).capture) fun req => do
    load r src req cap
    return .object cap.promise

end DynamicImport

/-- Evaluation and GetValue of both argument expressions may throw to
the caller. Only after those steps does a coercion or attribute failure
reject the newly created promise. -/
def evaluateImportCall (r : Realm) (specifier : Evaluation)
    (options : Option Evaluation := none) : Program Value := do
  let src := DynamicImport.referrer r (← Program.issue .contexts)
  let name ← evalValue r specifier
  let opts ← match options with
    | some expr => evalValue r expr
    | none => pure Value.undefined
  let cap ← newIntrinsicCapability r
  DynamicImport.start r src name opts cap

def hostGetImportMetaProperties (m : ModuleId) : Program (List (Key × Value)) :=
  .issue (.getImportMetaProperties m)

def hostFinalizeImportMeta (obj : ObjectId) (m : ModuleId) : Program Unit :=
  .issue (.finalizeImportMeta obj m)

/-- The null-prototype object is published on its Module Record only
after the host's second hook. Keep any other slot updates by the host. -/
def evaluateImportMeta (_r : Realm) : Program Value := do
  let some (.module m) := getActiveScriptOrModule (← Program.issue .contexts) | required none
  let src ← readModule m
  let .source .. := src.code | required none
  if let some obj := src.importMeta then return .object obj
  let obj ← ordinaryObjectCreate none
  for (k,v) in ← hostGetImportMetaProperties m do
    createDataPropertyOrThrow obj k v
  hostFinalizeImportMeta obj m
  writeModule m {← readModule m with importMeta := some obj}
  return .object obj


namespace ImportSchedule

/-- A queue position distinguishes even two equal pending requests. -/
inductive Position where
  | graph (index : Nat)
  | dynamic (index : Nat)
  deriving DecidableEq

def Position.present (h : Heap) : Position → Prop
  | .graph i => i < h.loadRequests.length
  | .dynamic i => i < h.dynamicRequests.length

/-- When an earlier entry in this queue is completed, the tracked request
moves one place toward its head. Appending requests cannot move it. -/
def Position.next (p : Position) (selected : Option Position) : Position :=
  match p,selected with
  | .graph i,some (.graph j) => .graph (if j < i then i-1 else i)
  | .dynamic i,some (.dynamic j) => .dynamic (if j < i then i-1 else i)
  | _,_ => p

/-- The eventual callback condition is inductive. Every pending position
must have a finite witness even on an infinite schedule. -/
inductive Completed (selected : Nat → Option Position) : Nat → Position → Prop where
  | now (chosen : selected n = some p) : Completed selected n p
  | later (other : selected n ≠ some p)
      (rest : Completed selected (n+1) (p.next (selected n))) : Completed selected n p

/-- A chosen position must run the corresponding FinishLoadingImportedModule
algorithm, including its cache and host consistency assertions. -/
def callback (δ : Dispatch) (before after : Heap) : Position → Prop
  | .graph i => ∃ r result, Runs δ before (finishLoadingImportedModule r i result) after (.ok ())
  | .dynamic i => ∃ r result, Runs δ before (finishDynamicImport r i result) after (.ok ())

/-- A projection of host activity onto deferred module callbacks. Between
callbacks there may be arbitrary new imports. Only the chosen entry can
leave either queue, and completions may themselves enqueue requests.
Finite executions extend with idle steps when there are no obligations. -/
structure Contract (δ : Dispatch) (heaps : Nat → Heap)
    (selected : Nat → Option Position) : Prop where
  finishes : ∀ n p, selected n = some p →
    p.present (heaps n) ∧ callback δ (heaps n) (heaps (n+1)) p
  graph : ∀ n, (match selected n with
    | some (.graph i) => (heaps n).loadRequests.eraseIdx i
    | _ => (heaps n).loadRequests) <+: (heaps (n+1)).loadRequests
  dynamic : ∀ n, (match selected n with
    | some (.dynamic i) => (heaps n).dynamicRequests.eraseIdx i
    | _ => (heaps n).dynamicRequests) <+: (heaps (n+1)).dynamicRequests
  eventual : ∀ n p, p.present (heaps n) → Completed selected n p

end ImportSchedule
end Ecma262.Runtime
