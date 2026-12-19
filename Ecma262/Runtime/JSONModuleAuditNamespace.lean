module

public import Ecma262.Runtime.JSONModuleAuditExecute

@[expose] public section

namespace Ecma262.Runtime.JSONModuleAudit
open Grammar EnvironmentRecords

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {h f : Heap} {r caller : Realm} {opts : ScriptSyntax.Options}
  {m : ModuleId} {x : ModuleRecord} {v old : Value} {env : EnvId} {o : ObjectId}
  {host : Host} {policy : Option Sort.Policy}

/-- The host request guard uses the source metadata, not the presence of
a default export. In particular an ordinary synthetic module cannot take
the place of a parsed JSON module on a JSON request. -/
theorem import_target (live : h.modules m = some x) (req : ModuleRequest) :
    Runs δ h (checkImportTarget req (.ok m)) f out ↔
      (ModuleLoading.jsonRequest req = true → x.jsonSource.isSome = true) ∧
      f = h ∧ out = .ok () := by
  simp only [checkImportTarget,Bind.bind,read_at live]
  cases ModuleLoading.jsonRequest req <;> cases x.jsonSource <;>
    simp only [Option.isSome,Option.isNone,Bool.false_and,Bool.true_and,Bool.false_eq_true,
      ite_false,ite_true,false_implies,implies_true,true_implies,true_and,false_and]
  all_goals
    constructor
    · intro run
      first | exact (no_required run).elim | cases run; exact ⟨rfl,rfl⟩
    · first | exact False.elim | rintro ⟨rfl,rfl⟩; exact .done

def cached (caller : Realm) (h : Heap) (m : ModuleId) (x : ModuleRecord) (o : ObjectId) :=
  (h.set o (moduleNamespaceCell caller m [moduleDefault])).setModule m
    {x with namespaceObject := some o}

theorem make_namespace (live : h.modules m = some x) (code : x.code = .defaultExport v)
    (unset : x.namespaceObject = none) (fresh : h.objects o = none) :
    Runs δ h (getModuleNamespace caller m) (cached caller h m x o) (.ok o) := by
  have no : x.cyclic = true → x.status ≠ .new ∧ x.status ≠ .unlinked := by
    simp [ModuleRecord.cyclic,code]
  have target : Resolves h.moduleGraph m moduleDefault (.binding ⟨m,.named moduleDefault⟩) :=
    ⟨[],by simpa using resolve live code moduleDefault []⟩
  refine .step (.moduleNamespace live no) ?_
  rw [unset]
  exact .step (.exportedNames ⟨_,names live code []⟩) (.step (.resolveExport target)
    (.step (.alloc fresh) (.step (.cacheNamespace live unset) .done)))

theorem cached_read (live : h.modules m = some x) (code : x.code = .defaultExport v)
    (installed : x.environment = some env) (found : h.envs env = some (binding x.realm old))
    (cachedId : x.namespaceObject = some o)
    (cell : h.objects o = some (moduleNamespaceCell caller m [moduleDefault])) :
    let δ := ecmaDispatch caller opts host policy
    Runs δ h (getModuleNamespace caller m) h (.ok o) ∧
    Runs δ h (Runtime.get o (.str moduleDefault)) h (.ok old) := by
  intro δ
  have no : x.cyclic = true → x.status ≠ .new ∧ x.status ≠ .unlinked := by
    simp [ModuleRecord.cyclic,code]
  constructor
  · refine .step (.moduleNamespace live no) ?_
    rw [cachedId]
    exact .done
  · let active := (h.contexts.head?.map ExecutionContext.realm).getD caller
    refine .step (.invoke cell (body := moduleNamespaceGet active m [moduleDefault] moduleDefault)
      ?_ (namespace_read live code installed found)) .done
    simp only [δ,active,ecmaDispatch,runtimeDispatch,moduleNamespaceCell,sortModuleExports,
      List.mergeSort_singleton,moduleNamespaceBody]

/-- A subsequent assignment is visible through the same cached namespace
object. There is no re-parsing or copying of the exported value. -/
theorem namespace_changes (live : h.modules m = some x) (code : x.code = .defaultExport v)
    (installed : x.environment = some env) (found : h.envs env = some (binding x.realm old))
    (unset : x.namespaceObject = none) (fresh : h.objects o = none) (next : Value) :
    let δ := ecmaDispatch caller opts host policy
    let before := cached caller h m x o
    let after := store before env (binding x.realm next)
    Runs δ h (getModuleNamespace caller m) before (.ok o) ∧
    Runs δ before (Runtime.get o (.str moduleDefault)) before (.ok old) ∧
    Runs δ before (setSyntheticModuleExport m moduleDefault next) after (.ok ()) ∧
    Runs δ after (getModuleNamespace caller m) after (.ok o) ∧
    Runs δ after (Runtime.get o (.str moduleDefault)) after (.ok next) := by
  intro δ before after
  have here : before.modules m = some {x with namespaceObject := some o} := get_set ..
  have cell : before.objects o = some (moduleNamespaceCell caller m [moduleDefault]) :=
    Heap.get_set ..
  have again : after.modules m = some {x with namespaceObject := some o} := here
  have updated : after.envs env = some (binding x.realm next) := at_store
  exact ⟨make_namespace live code unset fresh,
    (cached_read (caller := caller) (opts := opts) (host := host) (policy := policy)
      here code installed found rfl cell).2,
    (set here code installed found next).mpr ⟨rfl,rfl⟩,
    cached_read (x := {x with namespaceObject := some o}) again code installed updated rfl cell⟩

end Ecma262.Runtime.JSONModuleAudit
