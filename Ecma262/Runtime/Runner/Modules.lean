module

public import Ecma262.Runtime.Runner.Frontend
public import Ecma262.Runtime.Runner.Jobs

@[expose] public section

namespace Ecma262.Runtime.Runner.Modules

/-- A closed, in-memory host. Specifiers are exact ECMAScript Strings.
The host parses its inputs once, so repeated and cyclic requests resolve
to the same allocated Module Record. It performs no network or file IO. -/
structure UnitSource where
  name : JSString
  source : JSString
  json : Bool := false

abbrev Catalog := List (JSString × (Bool × ModuleId))

def catalog (units : List UnitSource) : Catalog :=
  units.zipIdx.map fun (u,i) => (u.name,u.json,⟨i⟩)

/-- The same hook services static requests and ImportCall. Even a
dynamic import occurring in a later job sees the original identities. -/
def host (r : Realm) (units : List UnitSource) : Host where
  agentSignifier := r.agentSignifier
  isolatedWaiters := true
  virtualClock := true
  random := some Random.testSource
  canAllocate := fun _ size _ => size ≤ allocationLimit
  importAttributes := ⟨[lit "type"]⟩
  loadImportedModule := fun _ request _ => do
    if let some (json,m) := (catalog units).lookup request.specifier then
      let expected := if json then [Grammar.ImportAttribute.mk (lit "type") (lit "json")] else []
      if request.attributes = expected then return some (.ok m)
    let err ← thrownValue r (.fault .typeError)
    return some (.error err)

/-- Check the address plan against each actual allocation. A difference
cannot be used as an ECMAScript exception or an import failure. -/
def register (r : Realm) (units : List UnitSource) : Program Unit := do
  unless (units.map (·.name)).Nodup do return ← required none
  for (unit,i) in units.zipIdx do
    let m ← if unit.json then parseJSONModule r unit.source
      else parseModule r (UTF16.stringToCodePoints unit.source)
    unless m.id = i do return ← required none

def settled (promise : ObjectId) : Program Value := do
  let some slots := (← read promise).promise | required none
  match slots.state with
  | .fulfilled v => return v
  | .rejected reason => .fail (.thrown reason)
  | .pending .. => required none

/-- This host answers all static requests synchronously. Evaluation
itself may suspend at top-level await. Return to the host before running
Promise jobs, even if the evaluation promise was fulfilled immediately. -/
def launch (r : Realm) (entry : JSString) (units : List UnitSource) :
    Program (ModuleId × ObjectId) := do
  register r units
  let some (_,m) := (catalog units).lookup entry | required none
  let loaded ← loadRequestedModules r m
  let _ ← settled loaded
  linkModule m
  let promise ← evaluateModule r m
  Program.issue (.replaceContexts [])
  return (m,promise)

/-- Observe exports via the exotic namespace object, after evaluation
settles. Live bindings are read by the normal internal methods. -/
def observe (r : Realm) (entry : ModuleId) (promise : ObjectId)
    (inspect : ObjectId → Program α) : Program α := do
  let _ ← settled promise
  Program.issue (.replaceContexts [{realm := r}])
  let ns ← getModuleNamespace r entry
  inspect ns

inductive Trace (δ : Dispatch) (r : Realm) (entry : JSString) (units : List UnitSource)
    (inspect : ObjectId → Program α) : Heap → Outcome α → Prop where
  | abrupt (failed : Runs δ empty (do initializeHostDefinedRealm r; launch r entry units)
        h (.error e)) : Trace δ r entry units inspect h (.error e)
  | complete
      (started : Runs δ empty (do initializeHostDefinedRealm r; launch r entry units)
        h (.ok (m,promise)))
      (jobs : Drained δ (fun _ => r) r h queue h')
      (endState : Runs δ h' (observe r m promise inspect) final result) :
      Trace δ r entry units inspect final result

def search (p : RealmLayout.Policies) (entry : JSString) (units : List UnitSource)
    (inspect : ObjectId → Program α) (parseBudget fuel jobLimit : Nat) :
    Search (Trace (dispatch (RealmLayout.realm p) (host (RealmLayout.realm p) units))
      (RealmLayout.realm p) entry units inspect) := do
  let r := RealmLayout.realm p
  let localHost := host r units
  let δ := dispatch r localHost
  let frames : Frames δ := Runner.frames r localHost
  let init := withReader (startRealm r localHost fuel) (chartReader parseBudget)
  let started ← follow init fuel (fun _ => launch r entry units) frames
  match started with
  | ⟨_,.error _,next,failed⟩ => return ⟨_,_,next,.abrupt failed⟩
  | ⟨h,.ok (m,promise),s,beginProof⟩ =>
    let batch ← drain δ frames (fun _ => r) r fuel jobLimit s h
    let answer ← evaluateWith δ frames fuel batch.next batch.heap (observe r m promise inspect)
    return ⟨_,_,answer.next,.complete beginProof batch.proof answer.proof⟩

theorem reached_jobs (iso : δ.host.isolatedWaiters = true)
    (jobs : Drained δ owner r h queue final) : Waiters.Trace.Between δ h final := by
  induction jobs with
  | done => exact id
  | next step _ ih =>
    cases step with
    | run _ _ _ run =>
      have next := Waiters.Trace.runtime iso run
      exact fun prior => ih (next prior)

theorem Trace.reached (iso : δ.host.isolatedWaiters = true)
    (tr : Trace δ r entry units inspect h out) : Waiters.Reached δ h := by
  cases tr with
  | abrupt failed => exact Waiters.Trace.runtime iso failed .start
  | complete started jobs observed =>
    exact Waiters.Trace.runtime iso observed
      (reached_jobs iso jobs (Waiters.Trace.runtime iso started .start))

/-- Include launch, the entire drained queue and namespace observation
in a single validated event log. -/
def run (p : RealmLayout.Policies) (entry : JSString) (units : List UnitSource)
    (inspect : ObjectId → Program α) (parseBudget fuel jobLimit : Nat) :=
  Waiters.checked (δ := dispatch (RealmLayout.realm p) (host (RealmLayout.realm p) units))
    (search p entry units inspect parseBudget fuel jobLimit) (fun tr => tr.reached rfl)

end Ecma262.Runtime.Runner.Modules
