module

public import Ecma262.Runtime.SwitchAudit.Evaluation
public import Ecma262.Runtime.LoopAudit.Labels

@[expose] public section

namespace Ecma262.Runtime.SwitchAudit
open ReferenceRecords
open LoopAudit (restoreHeap run_restore run_install run_allocate allocateEnv)
open ArgumentAudit (inspect run_inspect)

variable {δ : Dispatch} {r : Realm} {id : EnvId} {h final : Heap} {out : Outcome Completion}

def entered (h : Heap) (ctx : ExecutionContext) (stack : ContextStack) (id : EnvId) : Heap :=
  {h with contexts := {ctx with lexical := some id} :: stack}

/-- Install the fresh environment before the first selector. Every
outcome, including a raised exception, takes the same restoration path. -/
def scope (id : EnvId) (body : Effect Completion) : Effect Completion :=
  fun h final out => ∃ saved rest after, h.contexts = saved :: rest ∧
    body (entered h saved rest id) after out ∧ final = restoreHeap saved after

theorem run_scope (p : Statement) :
    run δ (withLexicalEnvironment id p) = scope id (run δ p) := by
  funext h final out
  apply propext
  change Runs δ h _ _ _ ↔ _
  simp only [withLexicalEnvironment,Bind.bind,EnvironmentRecords.context_iff]
  have inside (saved : ExecutionContext) :
      run δ (do
        setLexicalEnvironment (some id)
        let answer ← p.capture
        finishLexicalScope saved answer) =
        followed (LoopAudit.install id) (fun _ => inspect (run δ p) (LoopAudit.restore saved)) := by
    simp only [Bind.bind]
    rw [run_bind,run_install]
    simp only [run_inspect,run_restore]
  change (∃ saved, _ ∧ run δ _ h final out) ↔ _
  simp only [show ∀ saved, run δ (Program.bind (setLexicalEnvironment (some id))
    (fun _ => Program.bind p.capture (finishLexicalScope saved))) = _ from inside]
  constructor
  · rintro ⟨saved,top,(⟨_,_,⟨now,rest,stack,rfl,_⟩,after,answer,ran,eq,rfl⟩|
      ⟨_,⟨_,_,_,_,bad⟩,_⟩)⟩
    · simp [stack] at top
      subst now
      exact ⟨_,_,_,stack,ran,eq⟩
    contradiction
  rintro ⟨saved,rest,after,stack,ran,eq⟩
  exact ⟨saved,by simp [stack],.inl ⟨_,(),⟨saved,rest,stack,rfl,rfl⟩,after,out,ran,eq,rfl⟩⟩

/-- For a still-live frame the original LexicalEnvironment is restored,
without overwriting other changes to that frame or to the heap. -/
theorem restore_live {saved now : ExecutionContext} {stack : ContextStack}
    (top : final.contexts = now :: stack) (live : now.variableEnv = saved.variableEnv) :
    restoreHeap saved final =
      {final with contexts := {now with lexical := saved.lexical} :: stack} :=
  LoopAudit.restore_live top live

def afterTest (δ : Dispatch) (r : Realm) (decls : List BlockDeclaration)
    (cases : CaseBlock) (legacy : Bool) (input : Value) : Effect Completion :=
  fun h final out => ∃ saved, h.contexts.head? = some saved ∧
    (followed (allocateEnv saved.lexical) fun env =>
     followed (run δ (blockDeclarationInstantiation env decls (r.browser || legacy))) fun _ =>
       scope env (block δ r input cases)) h final out

def switching (δ : Dispatch) (r : Realm) (expr : Evaluation) (decls : List BlockDeclaration)
    (cases : CaseBlock) (legacy : Bool) : Effect Completion :=
  followed (evaluateValue δ r expr) (afterTest δ r decls cases legacy)

theorem run_switch (expr : Evaluation) (decls : List BlockDeclaration)
    (cases : CaseBlock) (legacy : Bool) :
    run δ (switchStatement r expr decls cases legacy) =
    switching δ r expr decls cases legacy := by
  simp only [switchStatement,switching,Bind.bind]
  rw [run_bind,run_eval]
  congr 1
  funext input h final out
  apply propext
  change Runs δ h _ _ _ ↔ _
  simp only [EnvironmentRecords.context_iff,afterTest]
  apply exists_congr
  intro saved
  apply and_congr_right
  intro _
  change run δ _ _ _ _ ↔ _
  rw [run_bind]
  simp only [run_allocate,run_bind,run_scope,run_block]

theorem filled_switch (expr : Evaluation) (decls : List BlockDeclaration)
    (cases : CaseBlock) (legacy : Bool) :
    Filled (switching δ r expr decls cases legacy) := by
  intro h final c run
  obtain ⟨_,input,_,_,_,rest⟩ := followed_ok.mp run
  obtain ⟨_,_,_,more⟩ := followed_ok.mp rest
  obtain ⟨_,_,_,_,_,_,_,ran,_⟩ := followed_ok.mp more
  exact filled_block cases _ _ c ran

/-- In the absence of declarations, entering the switch consists of
exactly one fresh allocation and the top context change. Even an empty
case block gets a fresh environment. -/
theorem no_declarations (cases : CaseBlock) (legacy : Bool) (input : Value) :
    afterTest δ r [] cases legacy input h final out ↔
      ∃ saved rest id after, h.contexts = saved :: rest ∧ h.envs id = none ∧
        block δ r input cases (BlockExecution.enter h saved rest id) after out ∧
        final = restoreHeap saved after := by
  have init (saved : ExecutionContext) (id : EnvId) (head : h.contexts.head? = some saved) :
      run δ (blockDeclarationInstantiation id [] (r.browser || legacy))
        (EnvironmentRecords.store h id (.declarative (.create saved.lexical))) =
      success () (EnvironmentRecords.store h id (.declarative (.create saved.lexical)))
      := by
    funext final out
    apply propext
    simp only [run,blockDeclarationInstantiation,Bind.bind,EnvironmentRecords.context_iff]
    change (∃ ctx, h.contexts.head? = some ctx ∧
      Runs δ (EnvironmentRecords.store h id (.declarative (.create saved.lexical))) (.done ()) final out) ↔ _
    simp only [head,Option.some.injEq,exists_eq_left']
    exact EnvironmentRecords.finish_iff
  constructor
  · rintro ⟨saved,top,(⟨_,chosen,⟨env,fresh,rfl,e⟩,ran⟩|⟨_,⟨_,_,_,impossible⟩,_⟩)⟩
    · have eq := Except.ok.inj e
      subst chosen
      unfold followed at ran
      simp only [init saved env top] at ran
      rcases ran with ⟨_,_,⟨rfl,_⟩,now,rest,after,stack,body,eq⟩|⟨_,⟨_,bad⟩,_⟩
      · change h.contexts = _ at stack
        simp [stack] at top
        subst now
        exact ⟨_,_,_,_,stack,fresh,body,eq⟩
      contradiction
    contradiction
  rintro ⟨saved,rest,id,after,stack,fresh,body,eq⟩
  have top : h.contexts.head? = some saved := by rw [stack];rfl
  refine ⟨saved,top,.inl ⟨_,id,⟨id,fresh,rfl,rfl⟩,.inl ⟨EnvironmentRecords.store h id (.declarative (.create saved.lexical)),(),?_,
      saved,rest,after,stack,body,eq⟩⟩⟩
  rw [init saved id top]
  exact ⟨rfl,rfl⟩

end Ecma262.Runtime.SwitchAudit
