module

public import Ecma262.Runtime.LoopAudit.Scope

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.WithAudit
open ReferenceRecords EnvironmentRecords
open ArgumentAudit (inspect run_inspect followed_assoc)
open LoopAudit (restoreHeap restore run_restore restore_live install run_install)

section
variable {δ : Dispatch} {r : Realm} {h final : Heap} {saved : ExecutionContext}
    {rest : ContextStack} {id : EnvId} {obj : ObjectId} {expr : Evaluation}
    {body : Statement} {out : Outcome Completion}

/-- The only effect of installing a scope on the live frame is to change
its lexical environment. -/
def installed (h : Heap) (saved : ExecutionContext) (rest : ContextStack) (id : EnvId) :=
  {h with contexts := {saved with lexical := some id} :: rest}

theorem run_installed (top : h.contexts = saved :: rest) :
    Runs δ h (withLexicalEnvironment id body) final out ↔
      ∃ after, Runs δ (installed h saved rest id) body after out ∧
        final = restoreHeap saved after := by
  simp only [withLexicalEnvironment,Bind.bind,context_iff,top,List.head?_cons,
    Option.some.injEq,exists_eq_left']
  change run δ _ _ _ _ ↔ _
  rw [run_bind,run_install]
  simp only [run_inspect,run_restore]
  simp only [followed,install,top,List.cons.injEq,inspect,restore,run,installed]
  grind

def record (obj : ObjectId) (saved : ExecutionContext) : ObjectEnv :=
  ⟨obj,true,saved.lexical⟩

def entered (h : Heap) (saved : ExecutionContext) (rest : ContextStack)
    (id : EnvId) (obj : ObjectId) : Heap :=
  installed (store h id (.object (record obj saved))) saved rest id

def scope (δ : Dispatch) (obj : ObjectId) (body : Statement) : Effect Completion :=
  fun h final out =>
    ∃ saved rest id after, h.contexts = saved :: rest ∧ h.envs id = none ∧
      Runs δ (entered h saved rest id obj) body after out ∧ final = restoreHeap saved after

def block (obj : ObjectId) (body : Statement) : Statement := do
  let env ← newEnv (.object ⟨obj,true,(← currentContext).lexical⟩)
  withLexicalEnvironment env body

theorem run_block : run δ (block obj body) = scope δ obj body := by
  funext h final out
  apply propext
  simp only [run,block,Bind.bind,context_iff]
  simp only [Conventions.question_iff,fresh_iff]
  cases top : h.contexts with
  | nil => simp [scope,top]
  | cons saved rest =>
    have stored (i : EnvId) :
        (store h i (.object (record obj saved))).contexts = saved :: rest := top
    simp only [List.head?_cons,Option.some.injEq,exists_eq_left',scope,top,List.cons.injEq]

    constructor
    · rintro (⟨_,i,⟨_,free,rfl,eq⟩,inside⟩|⟨_,⟨_,_,_,bad⟩,_⟩)
      · cases eq
        obtain ⟨_,stmt,restore⟩ := (run_installed (stored i)).mp inside
        exact ⟨_,_,_,_,⟨rfl,rfl⟩,free,stmt,restore⟩
      · contradiction
    · rintro ⟨_,_,i,after,⟨rfl,rfl⟩,free,stmt,restore⟩
      exact .inl ⟨_,_,⟨i,free,rfl,rfl⟩,(run_installed (stored i)).mpr ⟨after,stmt,restore⟩⟩

/-- An abrupt operand, reference read or ToObject conversion leaves the
body untouched. Empty completions (including empty jumps) acquire undefined
after the lexical environment is restored. -/
def execution (δ : Dispatch) (r : Realm) (expr : Evaluation) (body : Statement) :
    Effect Completion :=
  followed (evaluateValue δ r expr) fun v =>
    followed (objectFor r v) fun obj =>
      followed (scope δ obj body) fun answer => success (answer.updateEmpty .undefined)

theorem run_with :
    run δ (withStatement r expr body) = execution δ r expr body := by
  have regroup : withStatement r expr body = (do
      let v ← evalValue r expr
      let obj ← toObject r v
      let answer ← block obj body
      pure (answer.updateEmpty .undefined)) := by
    simp only [withStatement,block,Bind.bind,pure,Program.bind_assoc]
  rw [regroup]
  simp only [Bind.bind,pure,execution,run_bind,run_block,run_object,run_eval,run_done]

/-- All exits, including a raw program-level abrupt completion. The sole
update is on an empty normal, break or continue completion. -/
def updated (pending : Outcome Completion) : Outcome Completion :=
  pending.map (·.updateEmpty .undefined)

theorem updated_value (c : Completion) :
    (c.updateEmpty .undefined).value = some (c.value.getD .undefined) := by
  rcases c with (_|_)|_|_|⟨_|_,_⟩|⟨_|_,_⟩ <;> rfl

private theorem scope_exit :
    followed (scope δ obj body) (fun c => success (c.updateEmpty .undefined)) h final out ↔
      ∃ saved rest id after pending, h.contexts = saved :: rest ∧ h.envs id = none ∧
        Runs δ (entered h saved rest id obj) body after pending ∧
        final = restoreHeap saved after ∧ out = updated pending := by
  constructor
  · rintro (⟨_,_,⟨_,_,_,_,head,free,ran,leave⟩,rfl,rfl⟩|
        ⟨_,⟨_,_,_,_,head,free,ran,leave⟩,rfl⟩)
    all_goals exact ⟨_,_,_,_,_,head,free,ran,leave,rfl⟩
  · rintro ⟨_,_,_,_,pending,head,free,ran,leave,rfl⟩
    cases pending with
    | ok c => exact .inl ⟨_,_,⟨_,_,_,_,head,free,ran,leave⟩,rfl,rfl⟩
    | error err => exact .inr ⟨_,⟨_,_,_,_,head,free,ran,leave⟩,rfl⟩

/-- Only the live frame condition used by the runtime stack guard is
required, only after a reachable body run. No premise assumes restoration,
preserves the caller stack or restricts the returned completion. -/
def ReturnsToFrame (δ : Dispatch) (r : Realm) (expr : Evaluation) (body : Statement)
    (start : Heap) : Prop :=
  ∀ {mid v h obj saved rest id after pending},
    evaluateValue δ r expr start mid (.ok v) → objectFor r v mid h (.ok obj) →
    h.contexts = saved :: rest → h.envs id = none →
    Runs δ (entered h saved rest id obj) body after pending →
    ∃ now stack, after.contexts = now :: stack ∧ now.variableEnv = saved.variableEnv

end

/-- Direct rules for sec-with-statement-runtime-semantics-evaluation.
Each body outcome restores the lexical environment of the returning
context, keeping every other effect of the body. -/
inductive EvaluationOf (δ : Dispatch) (r : Realm) (expr : Evaluation) (body : Statement)
    (start : Heap) : Heap → Outcome Completion → Prop
  | expression (bad : evaluateValue δ r expr start final (.error err)) :
      EvaluationOf δ r expr body start final (.error err)
  | conversion (value : evaluateValue δ r expr start mid (.ok v))
      (bad : objectFor r v mid final (.error err)) :
      EvaluationOf δ r expr body start final (.error err)
  | statement {id : EnvId} (value : evaluateValue δ r expr start mid (.ok v))
      (object : objectFor r v mid h (.ok obj)) (top : h.contexts = saved :: rest)
      (free : h.envs id = none)
      (ran : Runs δ (entered h saved rest id obj) body after pending)
      (back : after.contexts = now :: stack) :
      EvaluationOf δ r expr body start
        {after with contexts := {now with lexical := saved.lexical} :: stack} (updated pending)

variable {δ : Dispatch} {r : Realm} {h final : Heap} {expr : Evaluation}
    {body : Statement} {out : Outcome Completion}

theorem evaluation_iff (live : ReturnsToFrame δ r expr body h) :
    Runs δ h (withStatement r expr body) final out ↔ EvaluationOf δ r expr body h final out := by
  change run δ _ _ _ _ ↔ _
  rw [run_with]
  constructor
  · rintro (⟨_,_,value,⟨_,_,object,inside⟩|⟨_,bad,rfl⟩⟩|⟨_,bad,rfl⟩)
    · obtain ⟨_,_,_,_,_,head,free,ran,rfl,rfl⟩ := scope_exit.mp inside
      obtain ⟨_,_,back,same⟩ := live value object head free ran
      rw [restore_live back same]
      exact .statement value object head free ran back
    · exact .conversion value bad
    · exact .expression bad
  · intro proof
    cases proof with
    | expression bad => exact .inr ⟨_,bad,rfl⟩
    | conversion value bad => exact .inl ⟨_,_,value,.inr ⟨_,bad,rfl⟩⟩
    | statement value object head free ran back =>
      obtain ⟨_,_,stack,same⟩ := live value object head free ran
      rw [back] at stack
      cases stack
      exact .inl ⟨_,_,value,.inl ⟨_,_,object,scope_exit.mpr
        ⟨_,_,_,_,_,head,free,ran,(restore_live back same).symm,rfl⟩⟩⟩

/-- A single completed execution needs the live-frame condition only at
its actual return. This rule does not require a global invariant on the
child program. -/
theorem returning {id : EnvId}
    (value : evaluateValue δ r expr h mid (.ok v))
    (object : objectFor r v mid inputHeap (.ok obj))
    (top : inputHeap.contexts = saved :: rest) (free : inputHeap.envs id = none)
    (ran : Runs δ (entered inputHeap saved rest id obj) body after pending)
    (back : after.contexts = now :: stack) (same : now.variableEnv = saved.variableEnv) :
    Runs δ h (withStatement r expr body)
      {after with contexts := {now with lexical := saved.lexical} :: stack} (updated pending) := by
  change run δ _ _ _ _
  rw [run_with]
  exact .inl ⟨_,_,value,.inl ⟨_,_,object,scope_exit.mpr
    ⟨_,_,_,_,_,top,free,ran,(restore_live back same).symm,rfl⟩⟩⟩

end Ecma262.Runtime.WithAudit
