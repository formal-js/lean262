module

public import Ecma262.Runtime.JSONModuleAuditLink
public import Ecma262.Runtime.ImportSchedule.Determined
public import Ecma262.Runtime.JobCallback.Laws
public import Ecma262.Runtime.PromiseAudit.States.Delivery

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.JSONModuleAudit
open Grammar EnvironmentRecords PromiseAudit.States

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {δ : Dispatch} {h f : Heap} {m : ModuleId} {env : EnvId} {x : ModuleRecord}
  {v old : Value} {r caller : Realm} {opts : ScriptSyntax.Options} {i k j : Nat}

private theorem captured {p : Program α} {k : Outcome α → Program β} {out : Outcome β} :
    Runs δ h (Program.bind p.capture k) f out ↔
      ∃ mid result, Runs δ h p mid result ∧ Runs δ mid (k result) f out := by
  rw [Conventions.steps_iff]
  constructor
  · rintro ⟨mid,answer,first,last⟩
    obtain ⟨result,rfl,run⟩ := JobCallback.uncapture first
    exact ⟨_,_,run,last⟩
  · rintro ⟨_,_,run,last⟩
    exact ⟨_,_,run.capture,last⟩

def execute (m : ModuleId) (r : Realm) (env : EnvId) (v : Value) :=
  withContext (moduleContext r m env 0)
    (exposeThrow r (setSyntheticModuleExport m moduleDefault v))

section
variable (live : h.modules m = some x) (code : x.code = .defaultExport v)
    (installed : x.environment = some env) (found : h.envs env = some (binding x.realm old))
include live code installed found

/-- The evaluation closure has exactly one observable effect. It installs
its captured value in the module's existing environment while the module
context is running. The context stack is restored before any promise is
created, and the slot and export names retain their identities. -/
theorem execute_iff :
    Runs δ h (execute m x.realm env v) f out ↔
      f = store h env (binding x.realm v) ∧ out = .ok () := by
  let ctx := moduleContext x.realm m env 0
  let inside := {h with contexts := ctx :: h.contexts}
  have slot : inside.envs env = some (binding x.realm old) := found
  have present : inside.modules m = some x := live
  constructor
  · intro run
    cases run with | step read rest =>
    obtain ⟨rfl,rfl⟩ := evidence read
    cases rest with | step push tail =>
    obtain ⟨rfl,rfl⟩ := (ImportSchedule.Determined.Action.plain .replaceContexts rfl).unique push
    change Runs δ inside (Program.bind
      (exposeThrow x.realm (setSyntheticModuleExport m moduleDefault v)).capture
      (fun a => do
        Program.issue (.replaceContexts _)
        Program.endWith a)) f out at tail
    obtain ⟨mid,result,wrapped,pop⟩ := captured.mp tail
    simp only [exposeThrow,Bind.bind,captured] at wrapped
    obtain ⟨_,_,assigned,last⟩ := wrapped
    obtain ⟨rfl,rfl⟩ := (set present code installed slot v).mp assigned
    cases last
    cases pop with | step restore done =>
    obtain ⟨rfl,rfl⟩ := (ImportSchedule.Determined.Action.plain .replaceContexts rfl).unique restore
    cases done
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    have assigned := (set (δ := δ) present code installed slot v).mpr ⟨rfl,rfl⟩
    exact withContext_restores _ _ _ ctx _ _ (Runs.expose_normal x.realm assigned)

def complete (r : Realm) : Program ObjectId := do
  let cap ← newIntrinsicCapability r
  ModuleEval.resolve cap
  return cap.promise

/-- Any possible behavior of a nonstandard dispatch is confined to
capability creation and resolution, after the binding has been set. -/
theorem synthetic_evaluate :
    Runs δ h (syntheticEvaluate r m) f out ↔
      Runs δ (store h env (binding x.realm v)) (complete r) f out := by
  simp only [syntheticEvaluate,Bind.bind,read_at live,code,installed,required_iff]
  constructor
  · rintro ⟨_,eq,tail⟩
    cases eq
    obtain ⟨_,_,exec,last⟩ := captured.mp tail
    obtain ⟨rfl,rfl⟩ := (execute_iff live code installed found).mp exec
    exact last
  · intro done
    refine ⟨env,rfl,?_⟩
    apply captured.mpr
    exact ⟨_,_,(execute_iff live code installed found).mpr ⟨rfl,rfl⟩,done⟩

theorem evaluate :
    Runs δ h (evaluateModule r m opts) f out ↔
      Runs δ (store h env (binding x.realm v)) (complete r) f out := by
  simp only [evaluateModule,Bind.bind,read_at live,ModuleRecord.cyclic,code]
  exact synthetic_evaluate live code installed found

/-- Namespace access resolves the binding at read time, whether before
or after evaluation or after a subsequent SetSyntheticModuleExport. -/
theorem namespace_read :
    Runs δ h (moduleNamespaceGet r m [moduleDefault] moduleDefault) h (.ok old) := by
  have target : Resolves h.moduleGraph m moduleDefault (.binding ⟨m,.named moduleDefault⟩) :=
    ⟨[],by simpa using resolve live code moduleDefault []⟩
  have moduleEnv : h.moduleEnv m = some env := by simp [Heap.moduleEnv,live,installed]
  refine .step (.resolveExport target) (.step .moduleEnv ?_)
  rw [show h.moduleEnv (⟨m,.named moduleDefault⟩ : ResolvedBinding).target = some env from moduleEnv]
  exact get found true

end

end Ecma262.Runtime.JSONModuleAudit
