module

public import Ecma262.Runtime.Runner.Random
public import Ecma262.Runtime.Runner.Waiters.Certified
public import Ecma262.Runtime.StableSort
public import Ecma262.Runtime.Runner.Script
public import Ecma262.Grammar.Chart.Total

@[expose] public section

namespace Ecma262.Runtime.Runner
open Grammar

/-- Used for every syntactic parse request, including source dynamically
constructed during evaluation. Positive evidence survives cache insertion. -/
def chartReader (budget : Nat) : ParseReader := fun cfg goal args src =>
  if syn : LexicalAudit.syntactic goal then
    match Chart.totalReadSource cfg goal args syn src budget with
    | .yes t parsed => .ok (.parsed t parsed)
    | .no bad => .ok (.rejected (fun ⟨t,ok⟩ => bad t ok))
  else .error "expected a syntactic parse goal"

def withReader {rel : Heap → Outcome α → Prop} (init : Search rel) (reader : ParseReader) :
    Search rel := do
  let a ← init
  return {a with next := {a.next with reader}}

/-- The source host supplies a stable comparison schedule. All calls
to user comparison functions remain real runtime transitions. -/
def dispatch (r : Realm) (host : Host) : Dispatch :=
  ecmaDispatch r {} host (some StableSort.policy)

theorem admissible (r : Realm) (host : Host) :
    SortDispatch.Admissible (dispatch r host) StableSort.policy :=
  StableSort.admissible rfl

def frames (r : Realm) (host : Host) : Frames (dispatch r host) :=
  {ecmaFrames r host {} (some StableSort.policy) with
   resolve := MethodCache.resolve r host (some StableSort.policy)}

def startRealm (r : Realm) (host : Host) (fuel : Nat) (hooks : RealmHooks := {}) :=
  evaluateWith _ (frames r host) fuel {} empty (initializeHostDefinedRealm r hooks)

/-- The largest Data Block or Shared Data Block the standalone hosts create.
CreateByteDataBlock and CreateSharedByteDataBlock leave the possible sizes to
the host. A larger request, including a maxByteLength reservation, throws a
RangeError instead of materializing every byte. -/
def allocationLimit : Nat := 2^20

/-- The default standalone model uses one isolated agent and a simulated
UTC clock starting at the epoch. Other clock streams can be supplied to dispatch. -/
def isolatedHost (a : Nat) (canSuspend : Bool := true) : Host where
  agentSignifier := a
  agentCanSuspend := canSuspend
  isolatedWaiters := true
  virtualClock := true
  random := some Random.testSource
  canAllocate := fun _ size _ => size ≤ allocationLimit

def runSource (p : RealmLayout.Policies) (text : SourceText)
    (parseBudget executionBudget : Nat) (hooks : RealmHooks := {}) :=
  Waiters.checkRuns (δ := dispatch (RealmLayout.realm p) (isolatedHost p.agentSignifier p.agentCanSuspend)) rfl <|
  follow (withReader (startRealm (RealmLayout.realm p) (isolatedHost p.agentSignifier p.agentCanSuspend) executionBudget hooks) (chartReader parseBudget))
    executionBudget (fun _ => script (RealmLayout.realm p) text)
    (frames (RealmLayout.realm p) (isolatedHost p.agentSignifier p.agentCanSuspend))

/-- The resulting derivation starts with an empty heap, before any realm
objects, script records, parse evidence, or global bindings exist. -/
theorem source_sound {p : RealmLayout.Policies} {text : SourceText} {hooks : RealmHooks}
    {parseBudget executionBudget : Nat} {result : ParseResult Completion}
    (success : normal (runSource p text parseBudget executionBudget hooks) = some result) :
    let r := RealmLayout.realm p
    ∃ h, Runs (dispatch r (isolatedHost p.agentSignifier p.agentCanSuspend)) empty
      (do initializeHostDefinedRealm r hooks; script r text) h (.ok result) :=
  by
    obtain ⟨h,run,_⟩ := normal_sound success
    exact ⟨h,run⟩

/-- A source result is witnessed by a complete agent run and a valid
memory execution of exactly its emitted events. -/
theorem source_memory {p : RealmLayout.Policies} {text : SourceText} {hooks : RealmHooks}
    {parseBudget executionBudget : Nat} {result : ParseResult Completion}
    (success : normal (runSource p text parseBudget executionBudget hooks) = some result) :
    let r := RealmLayout.realm p
    ∃ (h : Heap) (run : Runs (dispatch r (isolatedHost p.agentSignifier p.agentCanSuspend)) empty
      (do initializeHostDefinedRealm r hooks; script r text) h (.ok result)),
      ValidRuns (Waiters.execution p.agentSignifier h) (Single.runs (Single.pack run)) := by
  obtain ⟨h,run,verified⟩ := normal_sound success
  exact ⟨h,run,Waiters.joint run verified.valid verified.standard verified.bounds⟩

theorem source_schedule {p : RealmLayout.Policies} {text : SourceText} {hooks : RealmHooks}
    {parseBudget executionBudget : Nat} {result : ParseResult Completion}
    (success : normal (runSource p text parseBudget executionBudget hooks) = some result) :
    let r := RealmLayout.realm p
    let δ := dispatch r (isolatedHost p.agentSignifier p.agentCanSuspend)
    ∃ (h : Heap) (run : Runs δ empty
      (do initializeHostDefinedRealm r hooks; script r text) h (.ok result)),
      ∃ w : Memory.ExecutionWitness (Waiters.execution p.agentSignifier h),
      Nonempty (Memory.CompletedRuns w (Memory.Platform.ofSettings δ.host.agent)
        (Single.runs (Single.pack run))) := by
  obtain ⟨h,run,verified⟩ := normal_sound success
  exact ⟨h,run,_,⟨verified.completed run⟩⟩

end Ecma262.Runtime.Runner
