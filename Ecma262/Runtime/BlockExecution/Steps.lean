module

public import Ecma262.Runtime.BlockExecution.Preservation

@[expose] public section

namespace Ecma262.Runtime.BlockExecution

variable {δ : Dispatch} {r : Realm} {h mid final : Heap} {i : EnvId} {ctx : ExecutionContext}
    {rest : ContextStack} {stmt : Statement} {items : List Statement} {waitFor : Option AwaitOp}

theorem sequence_cons (first : Runs δ h stmt mid (.ok (.normal none)))
    (later : Runs δ mid (sequence items) final result) :
    Runs δ h (sequence (stmt :: items)) final result := by
  simp only [sequence,List.forIn_cons,Bind.bind,Program.bind_assoc]
  apply Runs.bind_normal first
  exact later

theorem complete (run : Runs δ h stmt final (.ok value)) :
    Runs δ h (completed r stmt) final (.ok value) := by
  simp only [completed,Bind.bind]
  exact Runs.bind_normal run.capture .done

theorem dispose (found : final.envs i = some (.declarative (.create parent)))
    (run : Runs δ h stmt final (.ok value)) :
    Runs δ h (do
      let out ← completed r stmt
      disposeResources r (← resourcesOf i) out waitFor) final (.ok value) := by
  simp only [Bind.bind]
  apply Runs.bind_normal (complete run)
  have resources : Runs δ final (resourcesOf i) final (.ok []) := by
    simp only [resourcesOf,Bind.bind,EnvironmentRecords.read_at found]
    exact .step .resolve .done
  exact Runs.bind_normal resources .done

def inside (ctx : ExecutionContext) (i : EnvId) : ExecutionContext :=
  {ctx with lexical := some i}

theorem set_lexical (stack : h.contexts = ctx :: rest) :
    Runs δ h (setLexicalEnvironment (some i))
      {h with contexts := inside ctx i :: rest} (.ok ()) := by
  refine .step .contexts ?_
  simp only [Program.issue,Program.bind,stack]
  refine .step .replaceTop ?_
  rw [stack]; exact .done

theorem finish_lexical (stack : final.contexts = inside ctx i :: rest) :
    Runs δ final (finishLexicalScope ctx answer) {final with contexts := ctx :: rest} answer := by
  refine .step .contexts ?_
  simp only [Program.issue,Program.bind,stack,inside,beq_self_eq_true,ite_true]
  refine .step .replaceTop ?_
  rw [stack]; exact .done

theorem lexical (stack : h.contexts = ctx :: rest)
    (run : Runs δ {h with contexts := inside ctx i :: rest} p final answer)
    (preserved : final.contexts = inside ctx i :: rest) :
    Runs δ h (withLexicalEnvironment i p) {final with contexts := ctx :: rest} answer := by
  simp only [withLexicalEnvironment,Bind.bind,EnvironmentRecords.context_iff]
  refine ⟨ctx,by rw [stack]; rfl,?_⟩
  apply Runs.bind_normal (set_lexical stack)
  exact Runs.bind_normal run.capture (finish_lexical preserved)

open EnvironmentRecords (store)

def enter (h : Heap) (ctx : ExecutionContext) (rest : ContextStack) (i : EnvId) : Heap :=
  {store h i (.declarative (.create ctx.lexical)) with contexts := inside ctx i :: rest}

/-- One nonempty block allocates its lexical environment, installs it,
runs its statement list, reads back the unchanged empty dispose stack,
and restores the pre-block lexical environment. -/
theorem block_cons (stack : h.contexts = ctx :: rest) (fresh : h.envs i = none)
    (run : Runs δ (enter h ctx rest i) (sequence (stmt :: items)) final (.ok (.normal none)))
    (kept : Preserved (enter h ctx rest i) final) :
    Runs δ h (blockStatement r [] (stmt :: items) legacy waitFor)
      {final with contexts := ctx :: rest} (.ok (.normal none)) := by
  let env := Environment.declarative (.create ctx.lexical)
  let allocated := store h i env
  have head : allocated.contexts.head? = some ctx := by
    change h.contexts.head? = some ctx
    rw [stack]; rfl
  have inst : Runs δ allocated (blockDeclarationInstantiation i [] (r.browser || legacy))
      allocated (.ok ()) := by
    simp only [blockDeclarationInstantiation,Bind.bind,EnvironmentRecords.context_iff]
    exact ⟨ctx,head,.done⟩
  have new : Runs δ h (newEnv env) allocated (.ok i) := .step (.newEnv fresh) .done
  have still : final.envs i = some (.declarative (.create ctx.lexical)) :=
    kept.old (by exact EnvironmentRecords.at_store)
  simp only [blockStatement,List.isEmpty_cons,Bool.false_eq_true,ite_false,Bind.bind,
    EnvironmentRecords.context_iff]
  refine ⟨ctx,by rw [stack]; rfl,?_⟩
  apply Runs.bind_normal new
  apply Runs.bind_normal inst
  exact lexical (h := allocated) (i := i) stack (dispose still run) kept.contexts

end Ecma262.Runtime.BlockExecution
