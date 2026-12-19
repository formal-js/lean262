module

public import Ecma262.Runtime.JSONModuleAuditParse
public import Ecma262.Runtime.EnvironmentRecords.Declarative
public import Ecma262.Runtime.ModuleLoading

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.JSONModuleAudit
open Grammar EnvironmentRecords ModuleResolution

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {h f : Heap} {m : ModuleId} {env : EnvId} {x : ModuleRecord}
  {v old : Value} {r : Realm} {opts : ScriptSyntax.Options}

theorem read_at {k : ModuleRecord → Program α} {out : Outcome α}
    (live : h.modules m = some x) :
    Runs δ h (Program.bind (readModule m) k) f out ↔ Runs δ h (k x) f out := by
  constructor
  · intro run
    cases run with | step cmd rest =>
    obtain ⟨_,found,rfl,rfl⟩ := HostLayer.Fields.storage cmd
    rw [live] at found
    cases found
    exact rest
  · exact fun r => .step (.readModule live) r

section
variable (live : h.modules m = some x) (code : x.code = .defaultExport v)
include live code

theorem views : h.moduleGraph m = some (.synthetic [moduleDefault]) := by
  simp only [Heap.moduleGraph,live,Option.map_some,ModuleRecord.view,code]
  rfl

theorem names (seen : ExportStarSet) :
    GetExportedNames h.moduleGraph m seen seen [moduleDefault] := by
  apply GetExportedNames.finish
  rw [namesAction,views live code]
  rfl

theorem resolve (name : JSString) (seen : ResolveSet) :
    ResolveExport h.moduleGraph m name seen seen
      (if name = moduleDefault then .binding ⟨m,.named name⟩ else .missing) := by
  apply ResolveExport.finish
  rw [resolveAction,views live code]
  change (if [moduleDefault].contains name then some (seen,ResolveAction.finish (.binding ⟨m,.named name⟩)) else some (seen,ResolveAction.finish .missing)) = _
  simp only [List.contains_eq_mem,List.mem_singleton,decide_eq_true_eq]
  split <;> rfl

theorem load (r : Realm) (hostData : Option Nat) (loader : ModuleLoader) :
    Runs δ h (loadRequestedModules r m hostData loader) f out ↔
      Runs δ h (promiseResolve r r.promiseConstructor .undefined) f out := by
  simp only [loadRequestedModules,Bind.bind,read_at live,ModuleRecord.cyclic,code]
  exact Iff.rfl

end

def empty (r : Realm) := ModuleEnv.create r.globalEnv

def holder (r : Realm) := Container.module (empty r)

def slot (r : Realm) (val : Option Value) :=
  (empty r).toDeclarative.put moduleDefault (some ⟨.mutableBinding false,val⟩)

def binding (r : Realm) (v : Value) := (holder r).embed (slot r (some v))

theorem local_value (r : Realm) (v : Option Value) :
    (slot r v).bindings moduleDefault = some ⟨.mutableBinding false,v⟩ := by
  simp [slot,Declarative.put]

private theorem put_again (r : Realm) (u v : Option Value) :
    (slot r u).put moduleDefault (some ⟨.mutableBinding false,v⟩) = slot r v := by
  unfold slot Declarative.put
  congr 1
  funext name
  split <;> simp_all

theorem get (found : h.envs env = some (binding r v)) (strict : Bool) :
    Runs δ h (getBindingValue env moduleDefault strict) h (.ok v) :=
  read_value_iff.mpr (.direct found (Container.routes (c := holder r)
    (d := slot r (some v)) rfl (by simp [Declarative.hasBinding,local_value])) (local_value ..))

theorem update (found : h.envs env = some (binding r old)) :
    Runs δ h (setMutableBinding env moduleDefault v true) f out ↔
      f = store h env (binding r v) ∧ out = .ok () := by
  rw [Container.set_iff (c := holder r) (d := slot r (some old)) found rfl
    (by simp [Declarative.hasBinding,local_value])]
  simp only [Declarative.setMutable,local_value,put_again]
  exact Iff.rfl

theorem set (live : h.modules m = some x) (code : x.code = .defaultExport v)
    (installed : x.environment = some env) (found : h.envs env = some (binding x.realm old))
    (next : Value) :
    Runs δ h (setSyntheticModuleExport m moduleDefault next) f out ↔
      f = store h env (binding x.realm next) ∧ out = .ok () := by
  simp only [setSyntheticModuleExport,Bind.bind,read_at live,syntheticNames,code,installed]
  change Runs δ h (Program.bind (required (some env))
    (fun e => setMutableBinding e moduleDefault next true)) _ _ ↔ _
  rw [required_iff]
  constructor
  · rintro ⟨e,same,done⟩
    cases same
    exact (update found).mp done
  · exact fun done => ⟨env,rfl,(update found).mpr done⟩

def linked (h : Heap) (m : ModuleId) (x : ModuleRecord) (env : EnvId) :=
  store (h.setModule m {x with environment := some env}) env (binding x.realm .undefined)

theorem linked_live (h : Heap) (m : ModuleId) (x : ModuleRecord) (env : EnvId) :
    (linked h m x env).modules m = some {x with environment := some env} :=
  get_set ..

private theorem initialize_slot (found : h.envs env = some (.module (empty r))) :
    Runs δ h (do
      createBinding env moduleDefault (.mutableBinding false)
      initializeBinding env moduleDefault .undefined) f out ↔
      f = store h env (binding r .undefined) ∧ out = .ok () := by
  let waiting := (holder r).embed (slot r none)
  have first : ∀ {mid answer}, Runs δ h (createBinding env moduleDefault (.mutableBinding false))
      mid answer ↔ mid = store h env waiting ∧ answer = .ok () :=
    Container.create_iff (c := holder r) (d := (empty r).toDeclarative) found rfl rfl
  have second := Container.initialize_iff (δ := δ) (after := f) (out := out)
    (c := holder r) (d := slot r none) (h := store h env waiting) (i := env)
    (v := .undefined) at_store rfl (local_value r none)
  rw [put_again,replace] at second
  simp only [Bind.bind,Conventions.steps_iff,first]
  constructor
  · rintro ⟨mid,ans,⟨rfl,rfl⟩,last⟩
    exact second.mp last
  · intro eq
    exact ⟨_,_,⟨rfl,rfl⟩,second.mpr eq⟩


private theorem init_one (i : EnvId) :
    (do
      for n in [moduleDefault] do
        createBinding i n (.mutableBinding false)
        initializeBinding i n .undefined : Program Unit) =
      (do createBinding i moduleDefault (.mutableBinding false)
          initializeBinding i moduleDefault .undefined) := by
  simp only [List.forIn_cons,List.forIn_nil,Bind.bind,Program.bind_assoc]
  exact congrArg (Program.bind (createBinding i moduleDefault (.mutableBinding false)))
    (funext fun _ => JSON.LiteralEvaluation.bind_done (initializeBinding i moduleDefault .undefined))

theorem synthetic_link (live : h.modules m = some x) (code : x.code = .defaultExport v) :
    Runs δ h (syntheticLink m) f out ↔
      ∃ i, h.envs i = none ∧ f = linked h m x i ∧ out = .ok () := by
  have ns : syntheticNames x = .done [moduleDefault] := by rw [syntheticNames,code]; rfl
  simp only [syntheticLink,Bind.bind,read_at live,ns]
  constructor
  · intro run
    cases run with | step first more =>
    obtain ⟨i,fresh,rfl,rfl⟩ := evidence first
    cases more with | step write last =>
    obtain ⟨_,rfl,rfl⟩ := HostLayer.Fields.storage write
    change Runs δ _ (do for n in [moduleDefault] do
      createBinding i n (.mutableBinding false)
      initializeBinding i n .undefined) f out at last
    rw [init_one] at last
    have present : ((store h i (.module (empty x.realm))).setModule m
      {x with environment := some i}).envs i = some (.module (empty x.realm)) := at_store
    obtain ⟨eq,ok⟩ := (initialize_slot present).mp last
    change f = store (store (h.setModule m {x with environment := some i}) i
      (.module (empty x.realm))) i _ at eq
    rw [replace] at eq
    exact ⟨i,fresh,eq,ok⟩
  · rintro ⟨i,free,rfl,rfl⟩
    have present : ((store h i (.module (empty x.realm))).setModule m
      {x with environment := some i}).envs i = some (.module (empty x.realm)) := at_store
    have seen : (store h i (.module (empty x.realm))).modules m = some x := live
    refine .step (.newEnv free) (.step (.writeModule seen) ?_)
    change Runs δ _ (do for n in [moduleDefault] do
      createBinding i n (.mutableBinding false)
      initializeBinding i n .undefined) _ _
    rw [init_one]
    exact (initialize_slot present).mpr ⟨(replace (h.setModule m {x with environment := some i})
      i (.module (empty x.realm)) (binding x.realm .undefined)).symm,rfl⟩

theorem link (live : h.modules m = some x) (code : x.code = .defaultExport v) :
    Runs δ h (linkModule m opts) f out ↔
      ∃ i, h.envs i = none ∧ f = linked h m x i ∧ out = .ok () := by
  simp only [linkModule,Bind.bind,read_at live,ModuleRecord.cyclic,code]
  exact synthetic_link live code

end Ecma262.Runtime.JSONModuleAudit
