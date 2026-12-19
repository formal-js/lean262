module

public import Ecma262.Runtime.Async

@[expose] public section

namespace Ecma262.Runtime
open Grammar

/-- A synchronous completion or a deferred request. The graph payload
is kept by the caller, never passed to the host for inspection. A host
must eventually finish each deferred request, using its current queue
index. This liveness condition concerns whole host schedules. -/
abbrev ModuleLoader :=
  ModuleId → ModuleRequest → Option Nat → Program (Option ModuleCompletion)

def deferModule : ModuleLoader := fun _ _ _ => return none

def hostLoadImportedModule (referrer : ImportReferrer) (request : ModuleRequest)
    (hostDefined : Option Nat) : Program (Option ModuleCompletion) :=
  .issue (.hostLoadImportedModule referrer request hostDefined)

def graphModuleLoader : ModuleLoader :=
  fun m req data => hostLoadImportedModule (.module m) req data

namespace ModuleLoading

def jsonRequest (req : ModuleRequest) : Bool :=
  req.attributes.contains ⟨lit "type",lit "json"⟩

def target? (loaded : List LoadedModuleRequest) (req : ModuleRequest) : Option ModuleId :=
  (loaded.find? (fun prior => moduleRequestsEqual prior.toModuleRequest req)).map (·.target)

/-- The failure list is host history, separate from [[LoadedModules]].
A host may throw different values on repeated failures. Once any call
succeeds, every equivalent request must succeed with the same identity.
An inconsistent completion has no execution, even for a closed graph. -/
def recordCompletion (loaded : List LoadedModuleRequest) (failed : List ModuleRequest)
    (req : ModuleRequest) (result : ModuleCompletion) :
    Option (List LoadedModuleRequest × List ModuleRequest) :=
  match result, target? loaded req with
  | .error _, some _ => none
  | .error _, none => some (loaded,addModuleRequest failed req)
  | .ok target, prior =>
    if failed.any (moduleRequestsEqual req) then none
    else match prior with
    | some m => if m = target then some (loaded,failed) else none
    | none => some (loaded ++ [⟨req,target⟩],failed)

end ModuleLoading

/-- Every successful result identifies an allocated Module Record.
ParseJSONModule records its provenance on the created module. -/
def checkImportTarget (request : ModuleRequest) (result : ModuleCompletion) : Program Unit := do
  if let .ok target := result then
    let record ← readModule target
    if ModuleLoading.jsonRequest request && record.jsonSource.isNone then
      return ← required none

/-- The common FinishLoadingImportedModule steps for a Cyclic Module
referrer. Static and dynamic imports share this history. -/
def checkModuleCompletion (referrer : ModuleId) (request : ModuleRequest)
    (result : ModuleCompletion) : Program Unit := do
  checkImportTarget request result
  let src ← readModule referrer
  unless src.cyclic do return ← required none
  let some (loaded,failed) :=
    ModuleLoading.recordCompletion src.loaded src.failedRequests request result
    | required none
  writeModule referrer {src with loaded, failedRequests := failed}

namespace ModuleLoading

def readState (id : Nat) : Program GraphLoadingState := .issue (.readLoadingState id)
def writeState (id : Nat) (s : GraphLoadingState) : Program Unit :=
  .issue (.writeLoadingState id s)

/-- A suspended InnerModuleLoading call retains the unprocessed requests
in source order followed by one return. A nested call runs before these
frames. Each graph gets a shared state in the heap across all resumptions. -/
inductive Frame where
  | enter (m : ModuleId)
  | request (m : ModuleId) (req : ModuleRequest)
  | leave
  | resume (result : ModuleCompletion)

abbrev Work := List Frame

def visit (s : GraphLoadingState) (m : ModuleId) (requests : List ModuleRequest) :=
  {s with
    visited := s.visited ++ [m]
    pendingModulesCount := s.pendingModulesCount + requests.length}

def expand (m : ModuleId) (requests : List ModuleRequest) (rest : Work) : Work :=
  requests.map (.request m) ++ .leave :: rest

def enter (id : Nat) (s : GraphLoadingState) (m : ModuleId) (rest : Work) :
    Program (Work ⊕ Unit) := do
  let src ← readModule m
  if src.cyclic && src.status == .new && !s.visited.contains m then
    writeState id (visit s m src.requests)
    return .inl (expand m src.requests rest)
  return .inl (.leave :: rest)

/-- Closing the graph precedes publication of the new statuses, which
in turn precedes the resolve call. Another graph may already have
transitioned some of these Module Records beyond the new status. -/
def leave (id : Nat) (s : GraphLoadingState) (rest : Work) : Program (Work ⊕ Unit) := do
  if s.pendingModulesCount = 0 then return ← required none
  let count := s.pendingModulesCount - 1
  let active := count != 0
  writeState id {s with pendingModulesCount := count, isLoading := active}
  if active then return .inl rest
  for m in s.visited do
    let record ← readModule m
    if record.status == .new then
      writeModule m {record with status := .unlinked}
  let _ ← call (.object s.capability.resolve) .undefined [.undefined]
  return .inr ()

/-- Finish the common bookkeeping before ContinueModuleLoading tests
[[IsLoading]]. A late success after a graph rejection still populates
the referrer's [[LoadedModules]]. -/
def finish (req : LoadRequest) (result : ModuleCompletion) (rest : Work) : Program Work := do
  checkModuleCompletion req.referrer req.request result
  return .resume result :: rest

def request (r : Realm) (loader : ModuleLoader) (id : Nat) (s : GraphLoadingState)
    (m : ModuleId) (req : ModuleRequest) (rest : Work) : Program (Work ⊕ Unit) := do
  unless allImportAttributesSupported (← Program.issue .supportedAttributes) req.attributes do
    let error ← thrownValue r (.fault .syntaxError)
    return .inl (.resume (.error error) :: rest)
  if let some target := target? (← readModule m).loaded req then
    return .inl (.enter target :: rest)
  let pending : LoadRequest := ⟨m,req,id,s.hostDefined⟩
  let .ok answer ← (loader m req s.hostDefined).capture | required none
  match answer with
  | none =>
    Program.issue (.requestModule pending)
    return .inl rest
  | some result => return .inl (← finish pending result rest)

/-- On rejection, neither the enclosing calls nor the remaining requests
may decrement [[PendingModulesCount]]. The closed flag makes every later
ContinueModuleLoading for this graph return without settling it again. -/
def resume (id : Nat) (s : GraphLoadingState) (result : ModuleCompletion) (rest : Work) :
    Program (Work ⊕ Unit) := do
  match result with
  | .ok target => return .inl (.enter target :: rest)
  | .error error =>
    writeState id {s with isLoading := false}
    let _ ← call (.object s.capability.reject) .undefined [error]
    return .inr ()

def step (r : Realm) (loader : ModuleLoader) (id : Nat) (work : Work) :
    Program (Work ⊕ Unit) := do
  let frame :: rest := work | return .inr ()
  let s ← readState id
  unless s.isLoading do
    if let .enter _ := frame then return ← required none
    return .inr ()
  match frame with
  | .enter m => enter id s m rest
  | .request m req => request r loader id s m req rest
  | .leave => leave id s rest
  | .resume result => resume id s result rest

def run (r : Realm) (loader : ModuleLoader) (id : Nat) (work : Work) : Program Unit :=
  Program.repeatFrom work (step r loader id)

end ModuleLoading

def innerModuleLoading (r : Realm) (state : Nat) (m : ModuleId)
    (loader : ModuleLoader := deferModule) : Program Unit :=
  ModuleLoading.run r loader state [.enter m]

def continueModuleLoading (r : Realm) (state : Nat) (result : ModuleCompletion)
    (loader : ModuleLoader := graphModuleLoader) : Program Unit :=
  ModuleLoading.run r loader state [.resume result]

/-- Consume exactly the selected outstanding host request, allowing
deferred completions to arrive in any order. Immediate completions use
the same finish and resume frames on the existing call stack. -/
def finishLoadingImportedModule (r : Realm) (index : Nat) (result : ModuleCompletion)
    (loader : ModuleLoader := graphModuleLoader) : Program Unit := do
  let req ← Program.issue (.takeRequest index)
  let work ← ModuleLoading.finish req result []
  ModuleLoading.run r loader req.state work

def syntheticLoadRequestedModules (r : Realm) : Program ObjectId :=
  promiseResolve r r.promiseConstructor .undefined

def loadRequestedModules (r : Realm) (m : ModuleId) (hostDefined : Option Nat := none)
    (loader : ModuleLoader := graphModuleLoader) : Program ObjectId := do
  unless (← readModule m).cyclic do return ← syntheticLoadRequestedModules r
  let capability ← newIntrinsicCapability r
  let id ← Program.issue (.newLoadingState {capability,hostDefined})
  innerModuleLoading r id m loader
  return capability.promise

end Ecma262.Runtime
