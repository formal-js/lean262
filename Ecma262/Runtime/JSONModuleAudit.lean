module

public import Ecma262.Runtime.JSONModuleAuditNamespace
public import Ecma262.Runtime.HostLayer.Rejections

@[expose] public section

namespace Ecma262.Runtime.JSONModuleAudit
open Grammar EnvironmentRecords PromiseAudit.States RealmStages

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {h f : Heap} {r caller : Realm} {opts : ScriptSyntax.Options}
  {i k j : Nat} {m : ModuleId} {x : ModuleRecord} {v : Value} {s : JSString} {env : EnvId}

/-- The intrinsic promise is resolved to undefined independently of the
exported value. In particular a thenable export is not assimilated. -/
def settled (r : Realm) (h : Heap) (k j : Nat) :=
  ended r (finish r h k j) ⟨k+1⟩ ⟨j+1⟩ false

structure Fulfilled (r : Realm) (h f : Heap) (k j : Nat) : Prop where
  cell : f.objects ⟨k+1⟩ = some (plain r (.fulfilled .undefined))
  state : hasState f ⟨k+1⟩ (.fulfilled .undefined)
  consumed : Spent f ⟨j+1⟩
  slots : Extends h f
  modules : f.modules = h.modules
  envs : f.envs = h.envs
  jobs : f.promiseJobs = h.promiseJobs
  contexts : f.contexts = h.contexts
  room : Clear ⟨f,k+4⟩
  free : vacant f (j+2)

/-- Both places where the synthetic methods require a fulfilled promise
can be executed with the actual intrinsics and fresh allocation space.
No job or host callback is needed. -/
theorem complete_run (live : PromiseAudit.Installed r h i)
    (clear : Clear ⟨h,k⟩) (free : vacant h j) :
    let f := settled r h k j
    Runs (ecmaDispatch caller opts) h (complete r) f (.ok ⟨k+1⟩) ∧
    Runs (ecmaDispatch caller opts) h (promiseResolve r r.promiseConstructor .undefined)
      f (.ok ⟨k+1⟩) ∧ Fulfilled r h f k j := by
  intro f
  obtain ⟨made,ext,cell,pair,valid,space,room,_⟩ :=
    factory (caller := caller) (opts := opts) live clear free
  obtain ⟨sent,_,state,_,_,_,_,objects,next,unused⟩ :=
    settle (caller := caller) (opts := opts) (ext.installed live) cell pair valid false space room
  have resolve : Runs (ecmaDispatch caller opts) (finish r h k j)
      (ModuleEval.resolve (capAt k)) f (.ok ()) := Runs.bind_normal sent .done
  have spent : Spent f ⟨j+1⟩ := (delivered_at r (finish r h k j) ⟨k+1⟩ ⟨j+1⟩ false .undefined).2.1
  refine ⟨Runs.bind_normal made (Runs.bind_normal resolve .done),
    ?_,
    ⟨state,⟨_,false,state,rfl⟩,spent,⟨?_,?_⟩,rfl,rfl,rfl,rfl,next,unused⟩⟩
  · apply Runs.bind_normal made
    exact Runs.bind_normal sent .done
  · intro o c old
    have ne : o ≠ ⟨k+1⟩ := by
      rintro rfl
      have blank := clear ⟨k+1⟩ (Nat.le_succ k)
      rw [old] at blank
      contradiction
    exact (objects o ne).trans (ext.1 _ _ old)
  · intro id p old
    have ne : id ≠ ⟨j+1⟩ := by
      rintro rfl
      have blank := free ⟨j+1⟩ (Nat.le_succ j)
      rw [old] at blank
      contradiction
    exact ((delivered_at r (finish r h k j) ⟨k+1⟩ ⟨j+1⟩ false .undefined).2.2.2.1 id ne).trans
      (ext.2 _ _ old)

/-- Execution from an existing default-export module. The loading promise
and the evaluation promise are different objects. The same environment is
read both times, and the synchronous importer observes a settled promise. -/
structure Execution (caller : Realm) (opts : ScriptSyntax.Options) (h : Heap) (m : ModuleId)
    (x : ModuleRecord) (env : EnvId) (v : Value) (k j : Nat) (loaded ready last : Heap) : Prop where
  load : ∀ data loader, Runs (ecmaDispatch caller opts) h (loadRequestedModules caller m data loader)
    loaded (.ok ⟨k+1⟩)
  loading : Fulfilled caller h loaded k j
  link : Runs (ecmaDispatch caller opts) loaded (linkModule m opts) ready (.ok ())
  initial : Runs (ecmaDispatch caller opts) ready
    (moduleNamespaceGet caller m [moduleDefault] moduleDefault) ready (.ok .undefined)
  evaluate : Runs (ecmaDispatch caller opts) ready (evaluateModule caller m opts) last (.ok ⟨k+4+1⟩)
  sync : Runs (ecmaDispatch caller opts) ready (evaluateModuleSync (syntheticEvaluate caller) m) last (.ok ())
  evaluation : Fulfilled caller (store ready env (binding x.realm v)) last (k+4) (j+2)
  distinct : (⟨k+1⟩ : ObjectId) ≠ ⟨k+4+1⟩
  module : last.modules m = some {x with environment := some env}
  slot : last.envs env = some (binding x.realm v)
  read : Runs (ecmaDispatch caller opts) last (moduleNamespaceGet caller m [moduleDefault] moduleDefault)
    last (.ok v)
  objects : Extends h last
  contexts : last.contexts = h.contexts
  jobs : last.promiseJobs = h.promiseJobs

theorem execute_default (live : h.modules m = some x) (code : x.code = .defaultExport v)
    (fresh : h.envs env = none)
    (promise : PromiseAudit.Installed caller h i) (clear : Clear ⟨h,k⟩) (free : vacant h j)
    (opts : ScriptSyntax.Options) :
    ∃ loaded ready last, Execution caller opts h m x env v k j loaded ready last := by
  let δ := ecmaDispatch caller opts
  let loaded := settled caller h k j
  obtain ⟨_,resolve,loading⟩ := complete_run (caller := caller) (opts := opts) promise clear free
  have seen : loaded.modules m = some x := live
  let ready := linked loaded m x env
  have seen' : ready.modules m = some {x with environment := some env} := linked_live ..
  have init : ready.envs env = some (binding x.realm .undefined) := at_store
  let assigned := store ready env (binding x.realm v)
  have keep : Extends loaded assigned := ⟨fun _ _ e => e,fun _ _ e => e⟩
  let last := settled caller assigned (k+4) (j+2)
  obtain ⟨resolved,_,evaluation⟩ := complete_run (caller := caller) (opts := opts)
    (h := assigned) (k := k+4) (j := j+2) (keep.installed (loading.slots.installed promise))
    (fun o hi => loading.room o hi) (fun id hi => loading.free id hi)
  have run : Runs δ ready (syntheticEvaluate caller m) last (.ok ⟨k+4+1⟩) :=
    (synthetic_evaluate seen' code rfl init).mpr resolved
  have acyclic : ({x with environment := some env} : ModuleRecord).cyclic = false := by
    simp only [ModuleRecord.cyclic,code]
  have final : last.modules m = some {x with environment := some env} := seen'
  have written : last.envs env = some (binding x.realm v) := at_store
  refine ⟨loaded,ready,last,fun data loader => (load live code caller data loader).mpr resolve,
    loading,(link seen code).mpr ⟨env,fresh,rfl,rfl⟩,namespace_read seen' code rfl init,
    (evaluate seen' code rfl init).mpr resolved,?_,evaluation,by simp,final,written,
    namespace_read final code rfl written,(loading.slots.trans keep).trans evaluation.slots,rfl,rfl⟩
  exact (HostLayer.Rejections.sync_iff seen' acyclic).mpr
    (.inl ⟨_,_,_,run,evaluation.cell,show last = last ∧ _ from ⟨rfl,rfl⟩⟩)

/-- Direct synthetic creation is defined for any language value, including
callable objects and thenables. Only the result of evaluation is used for
settlement, so the stored export itself does not undergo PromiseResolve. -/
theorem create_to_default (fresh : h.modules m = none) (room : h.envs env = none)
    (promise : PromiseAudit.Installed caller h i) (clear : Clear ⟨h,k⟩) (free : vacant h j)
    (r : Realm) (v : Value) (opts : ScriptSyntax.Options) :
    let saved := h.setModule m (record r v)
    Runs (ecmaDispatch r opts) h (createDefaultExportSyntheticModule r v) saved (.ok m) ∧
      ∃ loaded ready last, Execution caller opts saved m (record r v) env v k j loaded ready last := by
  intro saved
  have live : saved.modules m = some (record r v) := get_set ..
  have keep : Extends h saved := ⟨fun _ _ e => e,fun _ _ e => e⟩
  exact ⟨create.mpr ⟨m,fresh,rfl,rfl⟩,execute_default live (v := v) rfl room
    (keep.installed promise) (k := k) clear (j := j) free opts⟩

/-- Starting with any successful parse, recover its checked Script and
the very value produced by evaluation. The source marker and that value
survive loading and linking, and the default export denotes that value
by identity. Freshness requirements concern only subsequent allocations. -/
theorem parse_to_default (parse : Runs (ecmaDispatch r opts) h (parseJSONModule r s) f (.ok m))
    (fresh : f.envs env = none) (promise : PromiseAudit.Installed caller f i)
    (clear : Clear ⟨f,k⟩) (free : vacant f j) :
    ∃ node tree before v loaded ready last, JSON.Script.Derived r s node tree ∧
      Runs (ecmaDispatch r opts) h (JSON.Script.evaluate r node) before (.ok ⟨node,v⟩) ∧
      before.modules m = none ∧ f = before.setModule m (record r v (some s)) ∧
      Execution caller opts f m (record r v (some s)) env v k j loaded ready last := by
  obtain ⟨node,tree,before,v,d,work,blank,eq⟩ := normal_iff.mp parse
  have live : f.modules m = some (record r v (some s)) := by rw [eq]; exact get_set ..
  obtain ⟨_,_,_,exec⟩ := execute_default live (v := v) rfl fresh promise clear free opts
  exact ⟨node,tree,before,v,_,_,_,d,work,blank,eq,exec⟩

/-- The free tail left by the two intrinsic capabilities is sufficient
for GetModuleNamespace. Resolve the exported name through the actual
exotic [[Get]], then change it and read through the very same cache. -/
theorem Execution.namespace {loaded ready last : Heap} {source : Option JSString}
    (exec : Execution caller opts h m (record r v source) env v k j loaded ready last)
    (next : Value) :
    let δ := ecmaDispatch caller opts
    ∃ o before after, Runs δ last (getModuleNamespace caller m) before (.ok o) ∧
      Runs δ before (Runtime.get o (.str moduleDefault)) before (.ok v) ∧
      Runs δ before (setSyntheticModuleExport m moduleDefault next) after (.ok ()) ∧
      Runs δ after (getModuleNamespace caller m) after (.ok o) ∧
      Runs δ after (Runtime.get o (.str moduleDefault)) after (.ok next) := by
  intro δ
  have free : last.objects ⟨k+4+4⟩ = none := exec.evaluation.room _ (Nat.le_refl _)
  exact ⟨_,_,_,namespace_changes (caller := caller) (opts := opts) (host := {}) (policy := none)
    exec.module (v := v) rfl rfl exec.slot rfl free next⟩

/-- The grammar's unique refined Script suffices for all valid inputs.
An invalid input is rejected at ECMA-404 validation, even when wrapping
would produce a syntactically valid ECMAScript expression. -/
theorem all_inputs (r : Realm) (s : JSString) :
    (¬JSONText.Text (UTF16.stringToCodePoints s) ∧ parseJSONModule r s = .raise .syntaxError) ∨
      ∃ node tree, JSON.Script.Derived r s node tree ∧
        ∀ other, ASI.RefinedText {} .Script [] (JSON.Script.wrapped s) other →
          other = node ∧ parseJSONModule r s =
            Program.bind (JSON.Script.evaluate r other) (fun result => save r s result.value) := by
  rcases JSONAgreement.all_inputs r s with ⟨bad,_⟩ | ⟨node,t,d,unique⟩
  · exact .inl ⟨bad,invalid bad⟩
  · refine .inr ⟨node,t,d,fun other actual => ?_⟩
    obtain ⟨rfl,_⟩ := unique other actual
    exact ⟨rfl,parsed d⟩

end Ecma262.Runtime.JSONModuleAudit
