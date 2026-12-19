module

public import Ecma262.Runtime.AsyncFunctionAuditExecution
public import Ecma262.Runtime.Interfaces

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.AsyncFunctionAudit
open PromiseAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {r caller : Realm} {h f mid : Heap} {fn : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {ctx frame : ExecutionContext} {cap : PromiseCapability} {body : Statement}
    {v : Value} {i : Nat} {reject : Bool} {a : AsyncSuspension}

inductive Exit : Completion → Bool → Value → Prop
  | normal (value : Option Value) : Exit (.normal value) false .undefined
  | returned (v : Value) : Exit (.returnValue v) false v
  | thrown (v : Value) : Exit (.throw v) true v

def callback (cap : PromiseCapability) (reject : Bool) : ObjectId :=
  if reject then cap.reject else cap.resolve

theorem Exit.selected {result : Completion} (e : Exit result reject v) (cap : PromiseCapability) :
    asyncSettlement cap result = invoke (callback cap reject) (.call .undefined [v]) := by
  cases e <;> rfl

private theorem closed {result : Completion} {ignored : Value}
    (sent : Runs δ h (asyncSettlement cap result) f (.ok ignored)) :
    ∃ reject v, Exit result reject v ∧
      Runs δ h (invoke (callback cap reject) (.call .undefined [v])) f (.ok ignored) := by
  cases result with
  | normal value => exact ⟨_,_,.normal value,sent⟩
  | throw e => exact ⟨_,_,.thrown e,sent⟩
  | returnValue v => exact ⟨_,_,.returned v,sent⟩
  | _ =>
    change Runs δ h (Program.issue (.resolve none)) f _ at sent
    obtain ⟨_,bad,_⟩ := EnvironmentRecords.issued sent
    contradiction

def save (h mid : Heap) (i : Nat) (a : AsyncSuspension) : Heap :=
  {mid with contexts := h.contexts,suspensions := fun j =>
    if j = i then some a else mid.suspensions j}

theorem saved (h mid : Heap) (i : Nat) (a : AsyncSuspension) :
    (save h mid i a).suspensions i = some a ∧
    (∀ j, j ≠ i → (save h mid i a).suspensions j = mid.suspensions j) ∧
    (save h mid i a).contexts = h.contexts := by simp [save]; grind

/-- Exact inversion of AsyncBlockStart. The callback runs with the original
stack restored. On suspension no callback runs and the saved context may
have changed since the initial copy. -/
theorem block_iff :
    AsyncRun δ h ctx cap body f ↔
    (∃ mid result reject v ignored, Exit result reject v ∧
      Runs δ {h with contexts := ctx :: h.contexts} body mid (.ok result) ∧
      Runs δ {mid with contexts := h.contexts}
        (invoke (callback cap reject) (.call .undefined [v])) f (.ok ignored)) ∨
    (∃ mid i frame resume,
      Suspends δ {h with contexts := ctx :: h.contexts} body mid (.awaitAt i) resume ∧
      mid.contexts = frame :: h.contexts ∧ mid.suspensions i = none ∧
      f = save h mid i ⟨frame,cap,resume⟩) := by
  constructor
  · intro ran
    cases ran with
    | finish run sent =>
      obtain ⟨_,_,side,invoked⟩ := closed sent
      exact .inl ⟨_,_,_,_,_,side,run,invoked⟩
    | wait suspended top free => exact .inr ⟨_,_,_,_,suspended,top,free,rfl⟩
  · rintro (⟨_,_,_,_,_,side,run,invoked⟩|⟨_,_,_,_,suspended,top,free,rfl⟩)
    · exact .finish run ((side.selected _).symm ▸ invoked)
    · exact .wait suspended top free

theorem wait (ready : Runs δ {h with contexts := ctx :: h.contexts}
      (Interfaces.prepareAwait r v) mid (.ok i))
    (top : mid.contexts = frame :: h.contexts) (free : mid.suspensions i = none)
    (k : Outcome Value → Statement) (cap : PromiseCapability) :
    AsyncRun δ h ctx cap (Program.bind (await r v).capture k)
      (save h mid i ⟨frame,cap,k⟩) :=
  .wait (Interfaces.await_capture_then ready k) top free

def answer (reject : Bool) (v : Value) : Outcome Value :=
  if reject then .error (.thrown v) else .ok v

def take (h : Heap) (i : Nat) : Heap :=
  {h with suspensions := fun j => if j = i then none else h.suspensions j}

theorem taken (h : Heap) (i : Nat) :
    (take h i).suspensions i = none ∧
    (∀ j, j ≠ i → (take h i).suspensions j = h.suspensions j) := by simp [take]; grind

private def evidence (δ : Dispatch) (h f : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .claimGeneratorAwait i, out => out = .ok (h.generatorAwaits i) ∧
    f = {h with generatorAwaits := fun j => if j = i then none else h.generatorAwaits j}
  | _, .resumeAsync i response, out => out = .ok () ∧ ∃ a, h.suspensions i = some a ∧
    AsyncRun δ (take h i) a.context a.capability (a.resume response) f
  | _, _, _ => True

private theorem observed {cmd : Command α} (step : Executes δ h cmd f out) :
    evidence δ h f cmd out := by
  cases step <;> try exact True.intro
  case claimGeneratorAwait => exact ⟨rfl,rfl⟩
  case resumeAsync found run => exact ⟨rfl,_,found,run⟩

private theorem claim (ordinary : h.generatorAwaits i = none) :
    {h with generatorAwaits := fun j => if j = i then none else h.generatorAwaits j} = h := by
  have same : (fun j => if j = i then none else h.generatorAwaits j) = h.generatorAwaits := by
    funext j
    by_cases eq : j = i <;> simp [eq,ordinary]
  rw [same]

theorem resume_iff (ordinary : h.generatorAwaits i = none) (reject : Bool) (v : Value) :
    Runs δ h (resumeReaction r i reject v) f out ↔
      ∃ a, h.suspensions i = some a ∧
        AsyncRun δ (take h i) a.context a.capability (a.resume (answer reject v)) f ∧
        out = .ok .undefined := by
  constructor
  · intro ran
    cases ran with
    | step cmd tail =>
      obtain ⟨rfl,rfl⟩ := observed cmd
      rw [claim ordinary,ordinary] at tail
      cases tail with
      | step cmd done =>
        obtain ⟨rfl,_,found,again⟩ := observed cmd
        cases done
        exact ⟨_,found,again,rfl⟩
  · rintro ⟨_,found,again,rfl⟩
    refine .step .claimGeneratorAwait ?_
    rw [claim ordinary,ordinary]
    exact .step (.resumeAsync found again) .done

/-- Actual built-in call, including the reaction's own execution context.
A stale or missing suspension cannot be resumed, and a resumption may
suspend again using the same capability. -/
theorem reaction {result : Value} (code : Code r h fn (.promiseClosure (.resume i reject)))
    (ordinary : h.generatorAwaits i = none) (v : Value) :
    let δ := ecmaDispatch caller opts host policy
    Runs δ h (call (.object fn) .undefined [v]) f (.ok result) ↔
      ∃ a last, h.suspensions i = some a ∧
        AsyncRun δ (take (entered r fn h) i) a.context a.capability
          (a.resume (answer reject v)) last ∧ result = .undefined ∧
        f = {last with contexts := h.contexts} := by
  intro δ
  rw [code.call_iff,States.active_normal]
  have rule := fun (last : Heap) =>
    resume_iff (δ := δ) (r := r) (h := entered r fn h) (f := last) (out := .ok result)
      (i := i) ordinary reject v
  constructor
  · rintro ⟨last,run,rfl⟩
    obtain ⟨_,found,again,eq⟩ := (rule last).mp run
    exact ⟨_,last,found,again,Except.ok.inj eq,rfl⟩
  · rintro ⟨a,last,found,again,eq,rfl⟩
    exact ⟨last,(rule last).mpr ⟨a,found,again,congrArg Except.ok eq⟩,rfl⟩

end Ecma262.Runtime.AsyncFunctionAudit
