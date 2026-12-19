module

public import Ecma262.Runtime.TemplateSites.Origins
public import Ecma262.Runtime.Modules

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.TemplateSites
open Grammar TemplateAudit

variable {δ : Dispatch} {h mid final : Heap} {m n : ModuleId}
  {x : ModuleRecord} {ctx : ExecutionContext} {tree : Node}

private def moduleLaw (h final : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _,.readModule m,out => ∃ x, h.modules m = some x ∧ final = h ∧ out = .ok x
  | _,.writeModule m x,out => final = h.setModule m x ∧ out = .ok ()
  | _,_,_ => True

private theorem module_cmd {cmd : Command α} (e : Executes δ h cmd final out) :
    moduleLaw h final cmd out := by
  cases e <;> try exact True.intro
  case readModule found => exact ⟨_,found,rfl,rfl⟩
  case writeModule => exact ⟨rfl,rfl⟩

/-- The original, unmodified module code and the saved execution
context both survive Link's rollback, including when it resets a
different strongly connected component on the same stack. -/
theorem rollback {stack : List ModuleId}
    (run : Runs δ h (ModuleLink.rollback stack) final result)
    (found : h.modules m = some x) :
    ∃ status, final.modules m = some {x with status} := by
  induction stack generalizing h x with
  | nil =>
    rw [ModuleLink.rollback] at run
    cases run
    exact ⟨x.status,found⟩
  | cons n rest ih =>
    rw [ModuleLink.rollback] at run
    cases run with
    | step cmd more =>
      obtain ⟨other,seen,rfl,rfl⟩ := module_cmd cmd
      dsimp only [Program.bind] at more
      split at more
      · exact False.elim (EnvironmentRecords.no_required more)
      · cases more with
        | step update tail =>
          obtain ⟨rfl,rfl⟩ := module_cmd update
          by_cases same : m = n
          · subst n
            cases Option.some.inj (seen.symm.trans found)
            obtain ⟨s,eq⟩ := ih tail (x := {x with status := .unlinked})
              (by simp [Heap.setModule])
            exact ⟨s,eq⟩
          · exact ih tail (by simpa [Heap.setModule,same] using found)

theorem reused (has : tree.contains .TemplateLiteral = true) (δ : Dispatch)
    (h : Heap) (ctx : ExecutionContext) :
    Exact δ h (moduleTemplateRoot tree (some ctx)) h ctx.templateRoot := by
  simp only [moduleTemplateRoot,has,ite_true]
  exact .done _ _ _

theorem initial (has : tree.contains .TemplateLiteral = true) (δ : Dispatch) (h : Heap) :
    Exact δ h (moduleTemplateRoot tree none) {h with dynamicRootCount := h.dynamicRootCount+1}
      (fresh h) := by
  simp only [moduleTemplateRoot,has,ite_true]
  exact dynamic _ _

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- Initialization, including indirect exports, namespace-producing
imports and declaration instantiation. The context stored on the module
is the very context used to create its hoisted closures. -/
theorem initialized {entries : ModuleSyntax} (found : h.modules m = some x)
    (source : x.code = .source tree entries awaits)
    (run : Runs δ h (initializeModuleEnvironment m opts) final (.ok ())) :
    ∃ before rooted ready env root code entry,
      Extends (snapshot h) (snapshot before) ∧
      Runs δ before (moduleTemplateRoot tree x.context) rooted (.ok root) ∧
      snapshot ready = snapshot rooted ∧
      ModuleBody.compile x.realm tree opts = .ok code ∧
      let active := moduleContext x.realm m env root
      ready.modules m = some entry ∧ entry.context = some active ∧
      Runs δ ready (withContext active (moduleDeclarations env code)) final (.ok ()) := by
  unfold initializeModuleEnvironment at run
  cases run with
  | step cmd more =>
    obtain ⟨_,seen,rfl,rfl⟩ := module_cmd cmd
    cases Option.some.inj (seen.symm.trans found)
    dsimp only [Program.bind] at more
    rw [source] at more
    obtain ⟨_,_,exports,rest⟩ := Ecma262.Runtime.Conventions.bind_ok_split more
    obtain ⟨_,env,allocate,rest⟩ := Ecma262.Runtime.Conventions.bind_ok_split rest
    obtain ⟨_,_,save,rest⟩ := Ecma262.Runtime.Conventions.bind_ok_split rest
    obtain ⟨before,_,imports,rest⟩ := Ecma262.Runtime.Conventions.bind_ok_split rest
    obtain ⟨rooted,root,choice,rest⟩ := Ecma262.Runtime.Conventions.bind_ok_split rest
    have prior := (history exports).trans ((history allocate).trans
      ((history save).trans (history imports)))
    cases rest with
    | step read after =>
      obtain ⟨entry,_,rfl,rfl⟩ := module_cmd read
      rename_i current _
      cases after with
      | step write tail =>
        obtain ⟨rfl,rfl⟩ := module_cmd write
        dsimp only [Program.bind] at tail
        split at tail
        · exact False.elim (SourceSuccess.no_syntax_failure tail)
        · rename_i code ok
          let saved := {entry with context := some (moduleContext x.realm m env root)}
          refine ⟨before,_,current.setModule m saved,env,root,code,saved,prior,choice,rfl,ok,?_,rfl,tail⟩
          simp [Heap.setModule]

/-- On the first successful initialization the root lies in the
dynamic (odd) range, and its allocation has advanced the counter. -/
theorem first_module {entries : ModuleSyntax} (found : h.modules m = some x)
    (source : x.code = .source tree entries awaits) (has : tree.contains .TemplateLiteral = true)
    (noneYet : x.context = none)
    (run : Runs δ h (initializeModuleEnvironment m opts) final (.ok ())) :
    ∃ index ready env code entry, h.dynamicRootCount ≤ index ∧ index < final.dynamicRootCount ∧
      let active := moduleContext x.realm m env (2*index+1)
      ready.modules m = some entry ∧ entry.context = some active ∧
      Runs δ ready (withContext active (moduleDeclarations env code)) final (.ok ()) := by
  obtain ⟨before,rooted,ready,env,root,code,entry,prior,choice,same,_,saved,current,decl⟩ :=
    initialized found source run
  rw [noneYet] at choice
  obtain ⟨rfl,eq⟩ := (initial has δ before _ _).mp choice
  cases eq
  have advanced := (history decl).count
  rw [same] at advanced
  exact ⟨_,ready,env,code,entry,prior.count,advanced,saved,current,decl⟩

/-- A failed link resets status. A subsequent attempt with that record
may select a fresh environment, yet it passes precisely the original
site identity to all declarations and the saved execution context. -/
theorem relink {entries : ModuleSyntax} {stack : List ModuleId}
    (found : h.modules m = some x) (prior : x.context = some ctx)
    (source : x.code = .source tree entries awaits) (has : tree.contains .TemplateLiteral = true)
    (reset : Runs δ h (ModuleLink.rollback stack) mid (.ok ()))
    (retry : Runs δ mid (initializeModuleEnvironment m opts) final (.ok ())) :
    ∃ ready env code entry, Extends (snapshot h) (snapshot ready) ∧
      ModuleBody.compile x.realm tree opts = .ok code ∧
      let active := moduleContext x.realm m env ctx.templateRoot
      ready.modules m = some entry ∧ entry.context = some active ∧
      (∀ path, key active path = key ctx path) ∧
      Runs δ ready (withContext active (moduleDeclarations env code)) final (.ok ()) := by
  obtain ⟨status,now⟩ := rollback reset found
  obtain ⟨before,rooted,ready,env,root,code,entry,start,choice,same,ok,saved,current,decl⟩ :=
    initialized now source retry
  change Runs δ before (moduleTemplateRoot tree x.context) rooted (.ok root) at choice
  rw [prior] at choice
  obtain ⟨rfl,eq⟩ := (reused has δ before ctx _ _).mp choice
  cases eq
  exact ⟨ready,env,code,entry,by rw [same]; exact (history reset).trans start,
    ok,saved,current,fun _ => rfl,decl⟩

/-- Evaluation uses the context read from the module record, not the
context of a dynamic importer or of the job which scheduled evaluation. -/
theorem execute_async {entries : ModuleSyntax} (found : h.modules m = some x)
    (source : x.code = .source tree entries true) (saved : x.context = some ctx)
    (environment : x.environment = some env)
    (compiled : ModuleBody.compile x.realm tree opts = .ok code) :
    Runs δ h (executeModule m (some cap) opts) final (.ok ()) ↔ AsyncRun δ h ctx cap code.run final := by
  unfold executeModule
  constructor
  · intro run
    cases run with
    | step cmd tail =>
      obtain ⟨_,seen,rfl,rfl⟩ := module_cmd cmd
      cases Option.some.inj (seen.symm.trans found)
      dsimp only [Program.bind] at tail
      rw [source] at tail
      obtain ⟨_,eq,rest⟩ := EnvironmentRecords.required_iff.mp tail
      cases Option.some.inj (eq.symm.trans saved)
      obtain ⟨_,eq,body⟩ := EnvironmentRecords.required_iff.mp rest
      cases Option.some.inj (eq.symm.trans environment)
      rw [compiled] at body
      cases body with
      | startAsync launch ret => cases ret; exact launch
  · intro launch
    refine .step (.readModule found) ?_
    dsimp only [Program.bind]
    rw [source]
    refine EnvironmentRecords.required_iff.mpr ⟨ctx,saved,
      EnvironmentRecords.required_iff.mpr ⟨_,environment,?_⟩⟩
    rw [compiled]
    exact .startAsync launch .done

def synchronous (r : Realm) (env : EnvId) (code : ModuleBody.Code) : Statement := do
  let out ← code.run
  disposeResources r (← resourcesOf env) out

theorem execute_sync {entries : ModuleSyntax} (found : h.modules m = some x)
    (source : x.code = .source tree entries false) (saved : x.context = some ctx)
    (environment : x.environment = some env)
    (compiled : ModuleBody.compile x.realm tree opts = .ok code) :
    Runs δ h (executeModule m none opts) final (.ok ()) ↔
    ∃ value, Runs δ h (withContext ctx (synchronous x.realm env code)) final (.ok (.normal value)) := by
  unfold executeModule
  constructor
  · intro run
    cases run with
    | step cmd tail =>
      obtain ⟨_,seen,rfl,rfl⟩ := module_cmd cmd
      cases Option.some.inj (seen.symm.trans found)
      dsimp only [Program.bind] at tail
      rw [source] at tail
      obtain ⟨_,eq,rest⟩ := EnvironmentRecords.required_iff.mp tail
      cases Option.some.inj (eq.symm.trans saved)
      obtain ⟨_,eq,body⟩ := EnvironmentRecords.required_iff.mp rest
      cases Option.some.inj (eq.symm.trans environment)
      rw [compiled] at body
      obtain ⟨_,out,ran,ret⟩ := Ecma262.Runtime.Conventions.bind_ok_split body
      cases out
      all_goals first | exact False.elim (EnvironmentRecords.no_required ret) | cases ret
      exact ⟨_,ran⟩
  · rintro ⟨value,ran⟩
    refine .step (.readModule found) ?_
    dsimp only [Program.bind]
    rw [source]
    refine EnvironmentRecords.required_iff.mpr ⟨ctx,saved,
      EnvironmentRecords.required_iff.mpr ⟨_,environment,?_⟩⟩
    rw [compiled]
    exact Runs.bind_normal ran .done

end Ecma262.Runtime.TemplateSites
