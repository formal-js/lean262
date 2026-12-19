module

public import Ecma262.Runtime.GlobalAudit.Actions
public import Ecma262.Runtime.ParseScript

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.GlobalAudit
open ReferenceRecords

private def FrameEvidence (h f : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .replaceContexts stack, out => f = {h with contexts := stack} ∧ out = .ok ()
  | _, .readScript id, out => ∃ rec, h.scripts id = some rec ∧ f = h ∧ out = .ok rec
  | _, _, _ => True

private theorem frame {cmd : Command α} (step : Executes δ h cmd f out) :
    FrameEvidence h f cmd out := by
  cases step <;> try exact True.intro
  · exact ⟨rfl,rfl⟩
  · exact ⟨_,by assumption,rfl,rfl⟩

variable {δ : Dispatch} {h f : Heap} {p : Program α} {ctx : ExecutionContext}

theorem restored :
    Runs δ h (withContext ctx p) f result ↔
      ∃ m, Runs δ {h with contexts := ctx :: h.contexts} p m result ∧
        f = {m with contexts := h.contexts} := by
  constructor
  · intro proof
    cases proof with
    | step get before =>
      obtain ⟨rfl,rfl⟩ := EnvironmentRecords.evidence get
      cases before with
      | step push after =>
        obtain ⟨rfl,rfl⟩ := frame push
        change run δ (Program.bind p.capture _) _ _ _ at after
        rw [ArgumentAudit.run_inspect] at after
        obtain ⟨m,res,work,stop⟩ := after
        cases stop with
        | step pop ret =>
          obtain ⟨rfl,rfl⟩ := frame pop
          cases ret
          exact ⟨_,work,rfl⟩
  · rintro ⟨m,work,rfl⟩
    exact withContext_restores _ _ _ _ _ _ work

def instantiate (δ : Dispatch) (r : Realm) (b : BodyCode) : Effect Unit :=
  let steps := actions r.globalEnv b.lexical b.variables b.legacySites
  fun h f out =>
    match out with
    | .ok () => Prefix δ h steps f
    | .error err => ∃ left op right mid, steps = left ++ op :: right ∧
        Prefix δ h left mid ∧ Runs δ mid op f (.error err)

theorem run_instantiate (r : Realm) (b : BodyCode) :
    run δ (globalDeclarationInstantiation r.globalEnv b.lexical b.variables b.legacySites) =
      instantiate δ r b := by
  rw [exact_program]
  funext h f out
  cases out
  · exact propext failure_iff
  · exact propext success_iff

def fill : Completion → Completion
  | .normal none => .normal (some .undefined)
  | other => other

/-- Evaluate the body only after every declaration succeeds. A fault
creates a fresh error object before the caller is restored. -/
def inside (δ : Dispatch) (r : Realm) (b : BodyCode) : Effect Completion :=
  ArgumentAudit.inspect (followed (instantiate δ r b) fun _ =>
    followed (run δ b.run) fun c => success (fill c)) (LoopAudit.reify r)

def evaluation (δ : Dispatch) (r : Realm) (id : Nat) (b : BodyCode) : Effect Completion :=
  fun h final out => ∃ m,
    inside δ r b {h with contexts := scriptContext r id :: h.contexts} m out ∧
    final = {m with contexts := h.contexts}

theorem run_script (r : Realm) (id : Nat) (b : BodyCode) :
    run δ (scriptEvaluation r id b) = evaluation δ r id b := by
  have entered (ctx : ExecutionContext) (p : Statement) :
      run δ (withContext ctx p) = fun h f out =>
        ∃ m, run δ p {h with contexts := ctx :: h.contexts} m out ∧ f = {m with contexts := h.contexts} :=
    funext fun _ => funext fun _ => funext fun _ => propext restored
  simp only [scriptEvaluation,entered,LoopAudit.run_completed,Bind.bind,run_bind,run_instantiate]
  unfold evaluation inside
  apply congrArg (fun (work : Effect Completion) => fun (h f : Heap) out => ∃ m : Heap,
    work {h with contexts := scriptContext r id :: h.contexts} m out ∧ f = {m with contexts := h.contexts})
  congr 1; congr 1; funext u; congr 1; funext c
  rcases c with (_|_) | _ | _ | _ | _ <;> exact run_done _


theorem evaluated {id : Nat} {opts : ScriptSyntax.Options}
    (found : h.scripts id = some record)
    (compiled : ScriptSyntax.translatedScript record.realm opts {annexB := record.realm.browser}
      record.code = .ok b) :
    Runs δ h (evaluateScriptRecord id opts) f result ↔
      evaluation δ record.realm id (b.denote record.realm) h f result := by
  rw [← run_script]
  constructor
  · intro ev
    cases ev with
    | step read tail =>
      obtain ⟨_,eq,rfl,rfl⟩ := frame read
      cases found.symm.trans eq
      simpa only [Program.bind,compiled,ReferenceRecords.run] using tail
  · intro run
    refine .step (.readScript found) ?_
    simpa only [Program.bind,compiled,ReferenceRecords.run] using run

theorem caller {id : Nat} (ev : Runs δ h (scriptEvaluation r id b) f result) :
    f.contexts = h.contexts := by
  obtain ⟨m,_,rfl⟩ := restored.mp ev
  rfl

/-- When declaration instantiation raises, the body makes no contribution,
including when it has no finite executions at all. -/
theorem declaration_failure {r : Realm} {b : BodyCode} {id : Nat}
    {err : Abrupt} (failure : Runs δ {h with contexts := scriptContext r id :: h.contexts}
      (globalDeclarationInstantiation r.globalEnv b.lexical b.variables b.legacySites) m (.error err))
    (reported : LoopAudit.reify r (.error err) m f result) :
    Runs δ h (scriptEvaluation r id b) {f with contexts := h.contexts} result := by
  change run δ _ _ _ _
  rw [run_script]
  have bad : instantiate δ r b {h with contexts := scriptContext r id :: h.contexts} m (.error err) := by
    rw [← run_instantiate]
    exact failure
  exact ⟨f,⟨m,.error err,.inr ⟨_,bad,rfl⟩,reported⟩,rfl⟩

end Ecma262.Runtime.GlobalAudit
