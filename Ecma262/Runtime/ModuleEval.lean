module

public import Ecma262.Runtime.Async

@[expose] public section

namespace Ecma262.Runtime

namespace ModuleEval
abbrev Execute := ModuleId → Option PromiseCapability → Program Unit
abbrev Synthetic := ModuleId → Program ObjectId

def resolve (cap : PromiseCapability) : Program Unit := do
  let _ ← call (.object cap.resolve) .undefined [.undefined]

def reject (cap : PromiseCapability) (error : Value) : Program Unit := do
  let _ ← call (.object cap.reject) .undefined [error]

def asyncActive (x : ModuleRecord) : Bool :=
  x.status == .evaluatingAsync && x.evaluationError.isNone &&
    match x.asyncEvaluationOrder with | .order _ => true | _ => false

def completed (x : ModuleRecord) : Bool :=
  x.status == .evaluated || x.status == .evaluatingAsync

end ModuleEval

def incrementModuleAsyncEvaluationCount : Program Nat := .issue .incrementModuleOrder

/-- Only non-cyclic modules use this operation. Their Evaluate method
returns an already settled Promise, so no job or await is needed. -/
def evaluateModuleSync (synthetic : ModuleEval.Synthetic) (m : ModuleId) : Program Unit := do
  if (← readModule m).cyclic then return ← required none
  let promise ← synthetic m
  let c ← read promise
  let some slots := c.promise | required none
  match slots.state with
  | .fulfilled _ => return ()
  | .rejected reason =>
    unless slots.handled do rejectionTracker promise true
    write promise {c with promise := some {slots with handled := true}}
    .fail (.thrown reason)
  | .pending .. => required none

def executeAsyncModule (r : Realm) (execute : ModuleEval.Execute) (m : ModuleId) :
    Program Unit := do
  let x ← readModule m
  unless (x.status == .evaluating || x.status == .evaluatingAsync) && x.hasTLA do
    return ← required none
  let cap ← newIntrinsicCapability r
  let yes ← createBuiltinFunction r (.moduleFulfilled m) 0 (.str JSString.empty)
  let no ← createBuiltinFunction r (.moduleRejected m) 0 (.str JSString.empty)
  let _ ← performPromiseThen r cap.promise (.object yes) (.object no)
  execute m (some cap)

/-- A zero count enqueues the ancestor once. Synchronous ancestors expose
their own parents immediately, ahead of the unprocessed siblings. A TLA
ancestor exposes its parents only when its own promise settles. -/
def gatherAvailableAncestors (m : ModuleId) (execList : List ModuleId := []) :
    Program (List ModuleId) := do
  let parents := (← readModule m).asyncParentModules
  Program.repeatFrom (parents,execList) fun (work,ready) => do
    let p :: more := work | return .inr ready
    if ready.contains p then return .inl (more,ready)
    let x ← readModule p
    let some root := x.cycleRoot | required none
    if (← readModule root).evaluationError.isSome then return .inl (more,ready)
    unless ModuleEval.asyncActive x do return ← required none
    let some (left+1) := x.pendingAsyncDependencies | required none
    writeModule p {x with pendingAsyncDependencies := some left}
    if left > 0 then return .inl (more,ready)
    let next := if x.hasTLA then more else x.asyncParentModules ++ more
    return .inl (next,ready ++ [p])

/-- Mark the module before following parent edges. The evaluated test
therefore handles cycles as well as a rejection shared by two branches. -/
def asyncModuleExecutionRejected (m : ModuleId) (error : Value) : Program Unit :=
  Program.repeatFrom [m] fun work => do
    let id :: more := work | return .inr ()
    let x ← readModule id
    if x.status == .evaluated then
      if x.evaluationError.isNone then return ← required none
      return .inl more
    unless ModuleEval.asyncActive x do return ← required none
    writeModule id {x with status := .evaluated, asyncEvaluationOrder := .done,
                            evaluationError := some error}
    if let some cap := x.topLevelCapability then
      if x.cycleRoot ≠ some id then return ← required none
      ModuleEval.reject cap error
    return .inl (x.asyncParentModules ++ more)

namespace ModuleEval

def finishAsync (m : ModuleId) (x : ModuleRecord) : Program Unit := do
  writeModule m {x with asyncEvaluationOrder := .done, status := .evaluated}
  if let some cap := x.topLevelCapability then
    if x.cycleRoot ≠ some m then return ← required none
    resolve cap

def orderedIds (entries : List (Nat × ModuleId)) : List ModuleId :=
  (entries.mergeSort fun a b => a.1 ≤ b.1).map Prod.snd

def sortAncestors (ready : List ModuleId) : Program (List ModuleId) := do
  let entries ← ready.mapM fun m => do
    let x ← readModule m
    if x.pendingAsyncDependencies ≠ some 0 || x.evaluationError.isSome then return ← required none
    let .order i := x.asyncEvaluationOrder | required none
    return (i,m)
  return orderedIds entries

def resumeAncestor (r : Realm) (execute : Execute) (m : ModuleId) : Program Unit := do
  let x ← readModule m
  if x.status == .evaluated then
    if x.evaluationError.isNone then return ← required none
    return ()
  unless ModuleEval.asyncActive x do return ← required none
  if x.hasTLA then return ← executeAsyncModule r execute m
  match ← (execute m none).capture with
  | .error e => asyncModuleExecutionRejected m (← thrownValue x.realm e)
  | .ok _ => finishAsync m (← readModule m)

end ModuleEval

def asyncModuleExecutionFulfilled (r : Realm) (execute : ModuleEval.Execute) (m : ModuleId) :
    Program Unit := do
  let x ← readModule m
  if x.status == .evaluated then
    if x.evaluationError.isNone then return ← required none
    return ()
  unless ModuleEval.asyncActive x do return ← required none
  ModuleEval.finishAsync m x
  let ready ← gatherAvailableAncestors m
  for id in ← ModuleEval.sortAncestors ready do
    ModuleEval.resumeAncestor r execute id

def moduleFulfilled (r : Realm) (execute : ModuleEval.Execute) (m : ModuleId) :
    Program Value := do
  asyncModuleExecutionFulfilled r execute m
  return .undefined

def moduleRejected (m : ModuleId) (error : Value) : Program Value := do
  asyncModuleExecutionRejected m error
  return .undefined

namespace ModuleEval

/-- Continuation frames for the recursive algorithm. The DFS stack of
unfinished components is separate and can outlive a module's frames. -/
inductive Frame where
  | enter (m : ModuleId)
  | requests (m : ModuleId) (start : Nat) (rest : List Grammar.ModuleRequest)
  | dependency (parent child : ModuleId)

structure Traversal where
  todo : List Frame
  stack : List ModuleId
  index : Nat

def enter (synthetic : Synthetic) (m : ModuleId) (s : Traversal) : Program Traversal := do
  let x ← readModule m
  unless x.cyclic do
    evaluateModuleSync synthetic m
    return s
  match x.status with
  | .evaluatingAsync | .evaluated =>
    if let some err := x.evaluationError then return ← .fail (.thrown err)
    return s
  | .evaluating => return s
  | .linked =>
    writeModule m {x with status := .evaluating, dfsAncestorIndex := some s.index,
                          pendingAsyncDependencies := some 0}
    return ⟨.requests m s.index x.requests :: s.todo, m :: s.stack, s.index+1⟩
  | _ => required none

/-- A child still on the DFS stack supplies a lowlink. A child outside
the stack instead contributes the status and error of its cycle root. -/
def dependency (parent child : ModuleId) (stack : List ModuleId) : Program Unit := do
  let x ← readModule child
  unless x.cyclic do return ()
  if (x.status == .evaluating) != stack.contains child then return ← required none
  let target ← if x.status == .evaluating then do
    let p ← readModule parent
    let some a := p.dfsAncestorIndex | required none
    let some b := x.dfsAncestorIndex | required none
    writeModule parent {p with dfsAncestorIndex := some (min a b)}
    pure child
  else do
    unless completed x do return ← required none
    let some root := x.cycleRoot | required none
    let base ← readModule root
    unless completed base do return ← required none
    if let some err := base.evaluationError then return ← .fail (.thrown err)
    pure root
  if let .order _ := (← readModule target).asyncEvaluationOrder then
    let p ← readModule parent
    let some n := p.pendingAsyncDependencies | required none
    writeModule parent {p with pendingAsyncDependencies := some (n+1)}
    let t ← readModule target
    writeModule target {t with asyncParentModules := t.asyncParentModules ++ [parent]}

def startExecution (r : Realm) (execute : Execute) (m : ModuleId) : Program Unit := do
  let x ← readModule m
  let some pending := x.pendingAsyncDependencies | required none
  if x.hasTLA || pending > 0 then
    if x.asyncEvaluationOrder ≠ .unset then return ← required none
    let i ← incrementModuleAsyncEvaluationCount
    writeModule m {x with asyncEvaluationOrder := .order i}
    if pending == 0 then executeAsyncModule r execute m
  else
    exposeThrow x.realm (execute m none)

/-- The top of the internal stack is its head. Stop exactly at the
component root, leaving earlier incomplete components on the stack. -/
def closeComponent (root : ModuleId) : List ModuleId → Program (List ModuleId)
  | [] => required none
  | id :: rest => do
    let x ← readModule id
    unless x.cyclic do return ← required none
    let status ← match x.asyncEvaluationOrder with
      | .unset => pure ModuleStatus.evaluated
      | .order _ => pure ModuleStatus.evaluatingAsync
      | .done => required none
    writeModule id {x with status,cycleRoot := some root}
    if id = root then return rest
    closeComponent root rest

def step (r : Realm) (execute : Execute) (synthetic : Synthetic) (s : Traversal) :
    Frame → Program Traversal
  | .enter m => enter synthetic m s
  | .dependency parent child => do
    dependency parent child s.stack
    return s
  | .requests m start (request :: rest) => do
    let x ← readModule m
    let child ← required (getImportedModule x.loaded request)
    return {s with todo := .enter child :: .dependency m child :: .requests m start rest :: s.todo}
  | .requests m start [] => do
    startExecution r execute m
    let some low := (← readModule m).dfsAncestorIndex | required none
    if s.stack.count m ≠ 1 ∨ low > start then return ← required none
    if low = start then return {s with stack := ← closeComponent m s.stack}
    return s

end ModuleEval

/-- Return the caller's stack in specification order on both normal and
abrupt exits. A throwing ExecuteModule leaves its component available
to Evaluate for recording the same completion in every open member. -/
def innerModuleEvaluation (r : Realm) (execute : ModuleEval.Execute)
    (synthetic : ModuleEval.Synthetic) (m : ModuleId) (stack : List ModuleId) (index : Nat) :
    Program (List ModuleId × Outcome Nat) :=
  Program.repeatFrom (ModuleEval.Traversal.mk [.enter m] stack.reverse index) fun s => do
    let task :: later := s.todo | return .inr (s.stack.reverse,.ok s.index)
    match ← (ModuleEval.step r execute synthetic {s with todo := later} task).capture with
    | .ok next => return .inl next
    | .error err => return .inr (s.stack.reverse,.error err)

def evaluateCyclicModule (r : Realm) (execute : ModuleEval.Execute)
    (synthetic : ModuleEval.Synthetic) (m : ModuleId) : Program ObjectId := do
  let initial ← readModule m
  unless initial.cyclic do return ← required none
  let root ← match initial.status with
    | .linked => pure m
    | .evaluatingAsync | .evaluated => do
      if let some id := initial.cycleRoot then pure id
      else
        unless initial.status == .evaluated && initial.evaluationError.isSome do
          return ← required none
        pure m
    | _ => required none
  let x ← readModule root
  if let some existing := x.topLevelCapability then return existing.promise
  let cap ← newIntrinsicCapability r
  writeModule root {x with topLevelCapability := some cap}
  let (stack,result) ← innerModuleEvaluation r execute synthetic root [] 0
  match result with
  | .error e =>
    let error ← thrownValue x.realm e
    for id in stack do
      let openModule ← readModule id
      if openModule.status ≠ .evaluating then return ← required none
      writeModule id {openModule with status := .evaluated,evaluationError := some error}
    let failed ← readModule root
    unless failed.status == .evaluated && failed.evaluationError.any (·.sameValue error) do
      return ← required none
    ModuleEval.reject cap error
  | .ok _ =>
    let final ← readModule root
    unless ModuleEval.completed final && final.evaluationError.isNone do return ← required none
    if final.status == .evaluated then
      if let .order _ := final.asyncEvaluationOrder then return ← required none
      ModuleEval.resolve cap
    unless stack.isEmpty do return ← required none
  return cap.promise

end Ecma262.Runtime
