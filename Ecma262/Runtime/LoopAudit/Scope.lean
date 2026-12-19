module

public import Ecma262.Runtime.LoopAudit.Iteration

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LoopAudit
open ReferenceRecords
open ArgumentAudit (inspect run_inspect followed_assoc followed_done)

variable {δ : Dispatch} {r : Realm} {body decls : Statement} {labels names : List JSString}
    {check inc : Option Evaluation} {h final : Heap} {id : EnvId}
    {w : Option AwaitOp} {out : Outcome Completion} {ctx : ExecutionContext}

/-- Record abrupt generator returns and thrown values before disposing
resources. Internal faults acquire fresh error identities at this point. -/
def reify (r : Realm) : Outcome Completion → Effect Completion
  | .ok c => success c
  | .error (.returned v) => success (.returnValue v)
  | .error (.thrown v) => success (.throw v)
  | .error (.fault e) => followed (allocate (errorCell (r.errorProto (.native e))))
    fun o => success (.throw (.object o))

theorem run_completed (p : Statement) :
    run δ (completed r p) = inspect (run δ p) (reify r) := by
  simp only [completed,Bind.bind,run_inspect]
  congr 1
  funext result
  rcases result with (_|_|_) | _
  all_goals simp only [reify,thrownValue,Bind.bind,pure,run_bind,run_alloc,run_done,
    followed_success,followed_assoc]

def restoreHeap (saved : ExecutionContext) (h : Heap) : Heap :=
  match h.contexts with
  | [] => h
  | now :: rest =>
    if now.variableEnv == saved.variableEnv then
      {h with contexts := {now with lexical := saved.lexical} :: rest}
    else h

def restore (saved : ExecutionContext) (result : Outcome α) : Effect α :=
  fun h final answer => final = restoreHeap saved h ∧ answer = result

private theorem stack_bind (k : ContextStack → Program α) :
    run δ (Program.bind (Program.issue .contexts) k) =
      fun h => run δ (k h.contexts) h := by
  funext h final answer
  apply propext
  constructor
  · intro proof
    cases proof with
    | step get more =>
      obtain ⟨rfl,rfl⟩ := EnvironmentRecords.evidence get
      exact more
  · exact fun proof => .step .contexts proof

theorem run_restore (saved : ExecutionContext) (result : Outcome α) :
    run δ (finishLexicalScope saved result) = restore saved result := by
  simp only [finishLexicalScope,Bind.bind,stack_bind]
  funext h final answer
  unfold restore restoreHeap
  cases stack : h.contexts with
  | nil => exact propext EnvironmentRecords.finish_iff
  | cons now rest =>
    cases live : now.variableEnv == saved.variableEnv
    · simp only [live,Bool.false_eq_true,ite_false]
      exact propext EnvironmentRecords.finish_iff
    · simp only [live,ite_true,run_bind,run_replaceTop,followed,stack]
      simp only [run,EnvironmentRecords.finish_iff]
      grind

theorem restore_live {now : ExecutionContext} {stack : ContextStack}
    (top : h.contexts = now :: stack) (live : now.variableEnv = ctx.variableEnv) :
    restoreHeap ctx h = {h with contexts := {now with lexical := ctx.lexical} :: stack} := by
  simp [restoreHeap,top,live]

/-- The stack is always that of the loop declaration, even if a
per-iteration environment is active when the loop exits. -/
def cleanup (δ : Dispatch) (r : Realm) (id : EnvId) (w : Option AwaitOp)
    (loop : Effect Completion) : Effect Completion :=
  followed (inspect loop (reify r)) fun pending =>
  followed (run δ (resourcesOf id)) fun stack => run δ (disposeResources r stack pending w)

def scope (δ : Dispatch) (r : Realm) (id : EnvId) (w : Option AwaitOp)
    (loop : Effect Completion) : Effect Completion := fun h final out =>
  ∃ saved, h.contexts.head? = some saved ∧
    (followed (install id) fun _ => inspect (cleanup δ r id w loop) (restore saved)) h final out

theorem run_scope (p : Statement) :
    run δ (scopeWithDisposal r id p w) = scope δ r id w (run δ p) := by
  funext h final answer
  apply propext
  change Runs δ h _ _ _ ↔ _
  simp only [scopeWithDisposal,withLexicalEnvironment,Bind.bind,EnvironmentRecords.context_iff,scope]
  apply exists_congr
  intro saved
  apply and_congr_right
  intro _
  change run δ _ _ _ _ ↔ _
  rw [run_bind]
  simp only [run_install,run_inspect,run_restore,cleanup]
  simp only [run_bind,run_completed]

def instantiate (δ : Dispatch) (id : EnvId) (constant : Bool) :
    List JSString → Effect Unit
  | [] => success ()
  | n :: ns => followed (run δ (createBinding id n
      (if constant then .immutableBinding true else .mutableBinding false))) fun _ =>
    instantiate δ id constant ns

theorem run_instantiate (constant : Bool) (names : List JSString) :
    run δ (forDeclarationInstantiation id names constant) = instantiate δ id constant names := by
  induction names with
  | nil => exact run_done _
  | cons n ns ih =>
    simp only [forDeclarationInstantiation,List.forIn_cons,Bind.bind,Program.bind_assoc,
      pure,run_bind,run_done,followed_success,instantiate] at *
    rw [ih]

def start (δ : Dispatch) (decls : Statement) (loop : Effect Completion) : Effect Completion :=
  followed (run δ decls) fun
    | .normal _ => loop
    | c => success c

def lexical (δ : Dispatch) (r : Realm) (constant : Bool) (names : List JSString)
    (decls : Statement) (check inc : Option Evaluation) (body : Statement)
    (labels : List JSString) (w : Option AwaitOp) : Effect Completion := fun h final out =>
  ∃ ctx, h.contexts.head? = some ctx ∧
    (followed (allocateEnv ctx.lexical) fun env =>
      followed (instantiate δ env constant names) fun _ =>
        scope δ r env w (start δ decls (forExecution δ r check inc body
          (if constant then [] else names) labels))) h final out

theorem run_expression (init : Option Evaluation) :
    run δ (forLoop r (.expression init) check inc body labels w) =
      match init with
      | none => forExecution δ r check inc body [] labels
      | some e => followed (evaluateValue δ r e) fun _ => forExecution δ r check inc body [] labels := by
  cases init <;> simp only [forLoop,Bind.bind,run_bind,run_eval,run_forBody]

theorem run_variables :
    run δ (forLoop r (.variables decls) check inc body labels w) =
      start δ decls (forExecution δ r check inc body [] labels) := by
  simp only [forLoop,Bind.bind,start,run_bind]
  congr 1
  funext c
  cases c <;> first | exact run_forBody | exact run_done _

theorem run_lexical (constant : Bool) :
    run δ (forLoop r (.lexical constant names decls) check inc body labels w) =
      lexical δ r constant names decls check inc body labels w := by
  funext h final answer
  apply propext
  change Runs δ h _ _ _ ↔ _
  simp only [forLoop,Bind.bind,EnvironmentRecords.context_iff,lexical]
  apply exists_congr
  intro saved
  apply and_congr_right
  intro _
  change run δ _ _ _ _ ↔ _
  have init : run δ (do
      let result ← decls
      let .normal _ := result | return result
      forBody r check inc body (if constant then [] else names) labels) =
    start δ decls (forExecution δ r check inc body (if constant then [] else names) labels) := by
    simp only [Bind.bind,start,run_bind]
    congr 1
    funext c
    cases c <;> first | exact run_forBody | exact run_done _
  simp only [run_bind,run_allocate,run_instantiate,run_scope,← init]
  simp only [Bind.bind,run_bind]
  rfl

end Ecma262.Runtime.LoopAudit
