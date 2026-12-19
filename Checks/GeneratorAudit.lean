import Ecma262.Runtime.GeneratorAudit
import Checks.GeneratorSyntax
import Ecma262.Runtime.StatementAudit.Evaluation

namespace Checks.GeneratorAudit
open Ecma262 Runtime Runtime.GeneratorAudit
open GeneratorSyntax (expectedBody genBody syncTree)
open SimpleAudit (extend_suspension before)
open Enumeration (hasDone publish)
set_option maxRecDepth 16384
set_option maxHeartbeats 350000

variable {owner initial r : Realm} {h f : Heap} {ctx : ExecutionContext}
    {id g proto : ObjectId} {env : EnvId} {k : Outcome Value → Program Value}
    {v : Value} {op : GeneratorMethod} {p : Program Value} {pt : SuspensionPoint}
    {δ : Dispatch}

def dispose (owner : Realm) (env : EnvId) (result : Completion) : Statement := do
  disposeResources owner (← resourcesOf env) result

def expression (p : Program Value) : Statement := do
  return .normal (some (← p))

theorem compiled (r : Realm) : expectedBody.run r = expression (yieldOp r (.boolean false)) := by
  change sequence [_] = _
  rw [StatementAudit.one]
  simp only [IR.Stmt.denote,IR.Expr.denote_code,GeneratorSyntax.yielding_eval,expressionStatement,
    evalValue,expression,Bind.bind,pure,Program.bind_assoc]
  rfl

def single (owner : Realm) (env : EnvId) (p : Program Value) : Statement :=
  Program.bind (Runtime.completed owner (expression p)) (dispose owner env)

theorem pause_single (pause : Suspends δ h p f pt k) :
    Suspends δ h (single owner env p) f pt (fun x => single owner env (k x)) := by
  have expr : Suspends δ h (expression p) f pt (fun x => expression (k x)) :=
    extend_suspension pause (fun x => Program.done (Completion.normal (some x)))
  have collected : Suspends δ h (Runtime.completed owner (expression p)) f pt
      (fun x => Runtime.completed owner (expression (k x))) :=
    extend_suspension (ArrayFromAsync.pause_capture expr) _
  exact extend_suspension collected (dispose owner env)

def continuation (owner : Realm) (env : EnvId) (o : Outcome Value) :=
  single owner env (.endWith o)

theorem body_yield (top : h.contexts.head? = some ctx) (lex : ctx.lexical = some env)
    (sync : h.generatorKind = some false) (free : h.objects id = none) :
    ScriptSyntax.translateBody owner {} {} (genBody syncTree false) = .ok (.body expectedBody) ∧
    Suspends (ecmaDispatch initial) h (evaluateFunctionStatementList owner (expectedBody.denote owner))
      (publish owner h id (.boolean false) false) (.yielding (.object id))
      (continuation owner env) := by
  refine ⟨GeneratorSyntax.sync_body owner,?_⟩
  unfold evaluateFunctionStatementList
  rw [show (expectedBody.denote owner).run = expectedBody.run owner from rfl,compiled]
  refine before (p := currentContext) (x := ctx) (mid := h) ?_ ?_
  · refine .step .contexts ?_
    dsimp only [Program.bind]
    rw [top]
    exact .step .resolve .done
  · rw [lex]
    exact .step .resolve (pause_single ((yield_iff (fun _ _ _ _ _ => rfl) sync).mpr
      ⟨id,free,rfl,rfl,rfl⟩))

def resumed (op : GeneratorMethod) (v : Value) : Completion :=
  match op with
  | .next => .normal (some v)
  | .returnValue => .returnValue v
  | .throwValue => .throw v

theorem response {record : Environment} {bindings : Declarative} {pack : Declarative → Environment}
    (found : h.envs env = some record) (localEnv : declarativePart record = some (bindings,pack))
    (empty : bindings.resources = []) :
    Runs δ h (continuation owner env (op.input v)) h (.ok (resumed op v)) := by
  have eq : continuation owner env (op.input v) = dispose owner env (resumed op v) := by
    cases op <;> rfl
  rw [eq]
  refine .step (.readEnv found) ?_
  dsimp only [Program.bind]
  rw [localEnv]
  refine .step .resolve ?_
  dsimp only [Program.bind]
  rw [empty]
  exact .done

/-- The parsed generator body is `yield false;` (implicit return).
The second next must therefore ignore its input even though the
suspended expression receives it. The two other methods terminate
with the supplied return or exception. -/
theorem implicit_return {last : ObjectId} {record : Environment}
    {bindings : Declarative} {pack : Declarative → Environment}
    (live : h.objects g = some (GeneratorFunctions.initial false proto))
    (saved : h.generators g = some (GeneratorFunctions.frame ctx g
      (evaluateFunctionStatementList ctx.realm (expectedBody.denote ctx.realm))))
    (lex : ctx.lexical = some env)
    (found : h.envs env = some record) (localEnv : declarativePart record = some (bindings,pack))
    (empty : bindings.resources = [])
    (fresh : h.objects id = none) (free : h.objects last = none) (sep : last ≠ id)
    (op : GeneratorMethod) (a b : Value) (r : Realm) :
    let δ := ecmaDispatch r
    ∃ mid final out,
      Runs δ h (generatorMethod r .next (.object g) a) mid (.ok (.object id)) ∧
      mid.objects id = some (hasDone ctx.realm (.boolean false) false) ∧
      Runs δ mid (generatorMethod r op (.object g) b) final out ∧
      exhausted final g proto ∧ final.contexts = h.contexts ∧
      terminalResult r op (if op = .next then .undefined else b) last final out := by
  intro δ
  let base := GeneratorFunctions.initial false proto
  let slots : GeneratorSlots := {asynchronous := false}
  let current := {ctx with generator := some g}
  let active := marked h g base slots
  let begin := active.beginGenerator g current
  let offered := publish ctx.realm begin id (.boolean false) false
  let resume := continuation ctx.realm env
  let mid := afterYield offered h.contexts g current resume (.object id)
    (changed base slots .executing) {slots with state := .executing}
  have gi : g ≠ id := by rintro rfl; rw [live] at fresh; contradiction
  have lg : last ≠ g := by rintro rfl; rw [live] at free; contradiction
  have sync : begin.generatorKind = some false :=
    (reentry (δ := δ) (s := slots) current rfl rfl h base rfl).2.1
  have space : begin.objects id = none := (Heap.get_other _ _ _ _ gi.symm).trans fresh
  have pause := (body_yield (owner := ctx.realm) (initial := r) (ctx := current) rfl lex sync space).2
  have seen : offered.objects g = some (changed base slots .executing) := by
    simp only [offered,publish,Heap.get_other _ _ _ _ gi]
    exact Heap.get_set ..
  have step : Runs δ h (generatorMethod r .next (.object g) a) mid (.ok (.object id)) := by
    change ReferenceRecords.run (ecmaDispatch r) _ _ _ _
    rw [method_iff,accepted live rfl rfl rfl (by decide)]
    apply (entered_iff (r := r) (input := .ok a) live rfl saved).mpr
    exact ⟨offered,_,_,seen,rfl,.inr ⟨current,resume,_,pause,rfl,rfl,rfl⟩⟩
  have firstResult : mid.objects id = some (hasDone ctx.realm (.boolean false) false) := by
    change (offered.set g _).objects id = _
    rw [Heap.get_other _ _ _ _ gi.symm]
    exact Heap.get_set ..
  have kept : mid.generators g = some ⟨current,resume⟩ := by
    change (offered.storeFrame g (some ⟨current,resume⟩)).generators g = _
    simp [Heap.storeFrame]
  let cell := changed base slots .suspendedYield
  let executing := marked mid g cell {slots with state := .suspendedYield}
  let next := executing.beginGenerator g current
  let terminal := afterFinish next h.contexts g (changed base slots .executing)
    {slots with state := .executing}
  have vacant : terminal.objects last = none := by
    change (executing.set g _).objects last = _
    rw [Heap.get_other _ _ _ _ lg]
    change ((offered.set g _).set g _).objects last = _
    simp only [Heap.get_other _ _ _ _ lg,offered,publish,Heap.get_other _ _ _ _ sep]
    exact (Heap.get_other _ _ _ _ lg).trans free
  have endRun : ∀ f out, finish r (resumed op b) terminal f out →
      Runs δ mid (generatorMethod r op (.object g) b) f out := by
    intro f out answer
    have now : mid.objects g = some cell := Heap.get_set ..
    rw [again now rfl rfl rfl rfl kept]
    have body : Runs δ next (resume (op.input b)) next (.ok (resumed op b)) :=
      response found localEnv empty
    have currentCell : next.objects g = some (changed base slots .executing) := Heap.get_set ..
    exact ⟨next,_,_,currentCell,rfl,.inl ⟨_,body,answer⟩⟩
  have done : exhausted terminal g proto := by
    refine ⟨Heap.get_set ..,?_⟩
    change (executing.storeFrame g none).generators g = none
    simp [Heap.storeFrame]
  have normal (v : Value) : exhausted (publish r terminal last v true) g proto := by
    refine ⟨?_,done.2⟩
    simp only [publish,Heap.get_other _ _ _ _ lg.symm]
    exact done.1
  cases op
  · exact ⟨_,_,_,step,firstResult,endRun _ _ ⟨last,vacant,rfl,rfl⟩,normal .undefined,
      rfl,Heap.get_set ..,rfl⟩
  · exact ⟨_,_,_,step,firstResult,endRun _ _ ⟨last,vacant,rfl,rfl⟩,normal b,rfl,Heap.get_set ..,rfl⟩
  · exact ⟨_,_,_,step,firstResult,endRun _ _ ⟨rfl,rfl⟩,done,rfl,vacant,rfl⟩

end Checks.GeneratorAudit
