module

public import Ecma262.Runtime.ClassDefinition
public import Ecma262.Runtime.WithAudit.Execution

@[expose] public section

namespace Ecma262.Runtime.ClassAudit
open ReferenceRecords ClassDefinition
open ArgumentAudit (inspect run_inspect)
open LoopAudit (run_install install restore run_restore restore_live)

variable {δ : Dispatch} {h mid final : Heap} {env : EnvId}

def current : Effect ExecutionContext := fun h final answer =>
  ∃ ctx, h.contexts.head? = some ctx ∧ final = h ∧ answer = .ok ctx

theorem run_current : run δ currentContext = current := by
  funext h final out
  apply propext
  constructor
  · intro proof
    cases proof with
    | step cmd rest =>
      obtain ⟨rfl,rfl⟩ := EnvironmentRecords.evidence cmd
      cases rest with
      | step cmd endRun =>
        obtain ⟨ctx,head,rfl,rfl⟩ := EnvironmentRecords.evidence cmd
        cases endRun
        exact ⟨ctx,head,rfl,rfl⟩
  · rintro ⟨ctx,head,equal,rfl⟩
    subst final
    refine .step .contexts ?_
    change Runs _ _ (required h.contexts.head?) _ _
    rw [head]
    exact .step .resolve .done

/-- Lexical and private scopes have distinct lifetimes in the class
evaluation. In particular the class name is in scope during heritage
evaluation, while the enclosing private names are still active. -/
def lexical (env : EnvId) (p : Effect α) : Effect α :=
  followed current fun saved =>
    followed (install env) fun _ => inspect p (restore saved)

theorem run_lexical (env : EnvId) (p : Program α) :
    run δ (withLexicalEnvironment env p) = lexical env (run δ p) := by
  simp only [withLexicalEnvironment,Bind.bind,lexical]
  rw [run_bind,run_current]
  congr 1
  funext ctx
  rw [run_bind,run_install]
  simp only [run_inspect,run_restore]

def changePrivate (new : Option PrivateEnv) : Effect Unit := fun h final out =>
  ∃ ctx rest, h.contexts = ctx :: rest ∧
    final = {h with contexts := {ctx with privateEnv := new} :: rest} ∧ out = .ok ()

theorem run_changePrivate (new : Option PrivateEnv) :
    run δ (setPrivateEnvironment new) = changePrivate new := by
  funext h final out
  apply propext
  constructor
  · intro proof
    cases proof with
    | step cmd rest =>
      obtain ⟨rfl,rfl⟩ := EnvironmentRecords.evidence cmd
      rename_i h
      simp only [Program.bind] at rest
      cases top : h.contexts with
      | nil =>
        rw [top] at rest
        exact False.elim (EnvironmentRecords.no_required rest)
      | cons ctx stack =>
        rw [top] at rest
        change run δ (Program.issue (.replaceTop {ctx with privateEnv := new})) h final out at rest
        rw [LoopAudit.run_replaceTop] at rest
        obtain ⟨last,answer⟩ := rest
        exact ⟨ctx,stack,top,by rw [last,top]; rfl,answer⟩
  · rintro ⟨ctx,stack,top,rfl,rfl⟩
    refine .step .contexts ?_
    simp only [Program.bind]
    rw [top]
    change run δ (Program.issue (.replaceTop {ctx with privateEnv := new})) h _ _
    simp only [LoopAudit.run_replaceTop,top]
    exact ⟨rfl,trivial⟩


def privateScopeEffect (env : PrivateEnv) (p : Effect α) : Effect α :=
  followed current fun saved =>
    followed (changePrivate (some env)) fun _ =>
      inspect p fun result =>
        followed (changePrivate saved.privateEnv) fun _ =>
          fun h final out => final = h ∧ out = result

theorem run_private (env : PrivateEnv) (p : Program α) :
    run δ (withPrivateEnvironment env p) = privateScopeEffect env (run δ p) := by
  simp only [withPrivateEnvironment,Bind.bind,privateScopeEffect]
  rw [run_bind,run_current]
  congr 1
  funext ctx
  rw [run_bind,run_changePrivate]
  congr 1
  funext _
  rw [run_inspect]
  congr 1
  funext answer
  rw [run_bind,run_changePrivate]
  congr 1
  funext _ h final out
  exact propext EnvironmentRecords.finish_iff

theorem lex_exit {body : Effect α} {saved now : ExecutionContext} {rest stack : ContextStack}
    (active : h.contexts = saved :: rest)
    (ran : body (WithAudit.installed h saved rest env) mid answer)
    (back : mid.contexts = now :: stack) (same : now.variableEnv = saved.variableEnv) :
    lexical env body h {mid with contexts := {now with lexical := saved.lexical} :: stack}
      answer :=
  .inl ⟨h,saved,⟨saved,by rw [active]; rfl,rfl,rfl⟩,
    .inl ⟨_,(),⟨saved,rest,active,rfl,rfl⟩,mid,answer,ran,(restore_live back same).symm,rfl⟩⟩

def withPrivate (h : Heap) (ctx : ExecutionContext) (stack : ContextStack) (env : PrivateEnv) :=
  {h with contexts := {ctx with privateEnv := some env} :: stack}

theorem private_exit {body : Effect α} {saved now : ExecutionContext}
    {rest stack : ContextStack} {env : PrivateEnv} (active : h.contexts = saved :: rest)
    (ran : body (withPrivate h saved rest env) mid answer)
    (back : mid.contexts = now :: stack) :
    privateScopeEffect env body h
      {mid with contexts := {now with privateEnv := saved.privateEnv} :: stack} answer :=
  .inl ⟨h,saved,⟨saved,by rw [active]; rfl,rfl,rfl⟩,
    .inl ⟨_,(),⟨saved,rest,active,rfl,rfl⟩,mid,answer,ran,
      .inl ⟨_,(),⟨now,stack,back,rfl,rfl⟩,rfl,rfl⟩⟩⟩

end Ecma262.Runtime.ClassAudit
