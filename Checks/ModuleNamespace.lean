import Ecma262.Runtime.ModuleNamespace
import Checks.ModuleResolution

namespace Checks.ModuleNamespace
open Ecma262 Ecma262.Grammar Ecma262.Runtime

variable {r : Realm} {δ : Dispatch} {m target : ModuleId} {o : ObjectId} {h : Heap}
  {s localName : JSString} {names : List JSString} {c : Cell} {env : EnvId} {record : ModuleEnv}

theorem sorted (xs : List JSString) :
    (sortModuleExports xs).Pairwise (fun a b => a.val ≤ b.val) := by
  have ordered := List.pairwise_mergeSort
    (le := fun a b : JSString => decide (a.val ≤ b.val))
    (by
      intro a b c ab bc
      exact decide_eq_true (List.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc)))
    (by
      intro a b
      simp only [Bool.or_eq_true,decide_eq_true_eq]
      exact List.le_total _ _) xs
  simpa only [sortModuleExports,decide_eq_true_eq] using ordered

theorem preserves_exports (xs : List JSString) : (sortModuleExports xs).Perm xs :=
  List.mergeSort_perm _ _

theorem numeric_names_are_strings :
    sortModuleExports [lit "2",lit "10"] = [lit "10",lit "2"] := by
  simp [sortModuleExports]
  decide

theorem tag_descriptor :
    (moduleNamespaceCell r m names).base.own (.sym r.tagSymbol) =
      some ⟨.data (.string (lit "Module")) false,false,false⟩ := by
  simp [moduleNamespaceCell,Ordinary.preventExtensions,Ordinary.put]

theorem no_snapshot (name : JSString) :
    (moduleNamespaceCell r m names).base.own (.str name) = none := by
  simp [moduleNamespaceCell,Ordinary.preventExtensions,Ordinary.put,Ordinary.create]

theorem tag_follows_strings :
    moduleNamespaceBody r o (moduleNamespaceCell r m names) m (sortModuleExports names) .ownKeys =
      some (.done ((sortModuleExports names).map Key.str ++ [.sym r.tagSymbol])) := by
  simp [moduleNamespaceBody,moduleNamespaceCell,Ordinary.ownPropertyKeys,
    Ordinary.preventExtensions,Ordinary.put,Ordinary.create,Ordinary.arrayIndex]

theorem fixed_invariants (target : ObjectId) :
    moduleNamespaceBody r o c m names .getProto = some (.done none) ∧
    moduleNamespaceBody r o c m names (.setProto none) = some (.done true) ∧
    moduleNamespaceBody r o c m names (.setProto (some target)) = some (.done false) ∧
    moduleNamespaceBody r o c m names .extensible = some (.done false) ∧
    moduleNamespaceBody r o c m names .prevent = some (.done true) := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem never_set (k : Key) (value receiver : Value) :
    moduleNamespaceBody r o c m names (.set k value receiver) = some (.done false) := rfl

theorem absent (missing : s ∉ names) :
    moduleNamespaceGet r m names s = .done .undefined ∧
    moduleNamespaceOwn o names s = .done none ∧
    moduleNamespaceBody r o c m names (.has (.str s)) = some (.done false) ∧
    moduleNamespaceBody r o c m names (.delete (.str s)) = some (.done true) := by
  simp [moduleNamespaceBody,moduleNamespaceGet,moduleNamespaceOwn,missing]
  exact ⟨rfl,rfl⟩

theorem has_before_initialization (present : s ∈ names) :
    moduleNamespaceBody r o c m names (.has (.str s)) = some (.done true) ∧
    moduleNamespaceBody r o c m names (.delete (.str s)) = some (.done false) := by
  simp [moduleNamespaceBody,present]

theorem unchanged_data (v : Value) :
    moduleNamespaceCompatible v ⟨.data (some v) (some true),some true,some false⟩ = true := by
  simp [moduleNamespaceCompatible,Value.sameValue]

theorem same_value_required (v w : Value) :
    moduleNamespaceCompatible v {fields := .data (some w) none} = true ↔ w = v := by
  simp [moduleNamespaceCompatible,Value.sameValue]

theorem generic_or_accessor (v : Value) :
    moduleNamespaceCompatible v {fields := .accessor none none} = true ∧
    moduleNamespaceCompatible v {fields := .accessor (some none) none} = false ∧
    moduleNamespaceCompatible v {fields := .accessor none (some none)} = false :=
  ⟨rfl,rfl,rfl⟩

theorem invalid_changes (v : Value) :
    moduleNamespaceCompatible v {enumerable := some false} = false ∧
    moduleNamespaceCompatible v {configurable := some true} = false ∧
    moduleNamespaceCompatible v {fields := .data none (some false)} = false := ⟨rfl,rfl,rfl⟩

theorem negative_zero_differs :
    moduleNamespaceCompatible (.number .zero) {fields := .data (some (.number .negZero)) none} =
      false := rfl

theorem receiver_irrelevant (a b : Value) :
    moduleNamespaceBody r o c m names (.get (.str s) a) =
      moduleNamespaceBody r o c m names (.get (.str s) b) := rfl

/-- Whenever each ResolveExport call has a result, the filtering step
terminates without changing the heap, and retains precisely the binding results. -/
theorem unambiguous_exact
    (total : ∀ name ∈ names, ∃ result, Resolves h.moduleGraph m name result) :
    ∃ kept, Runs δ h (unambiguousExportNames m names) h (.ok kept) ∧
      ∀ name, name ∈ kept ↔ name ∈ names ∧
        ∃ binding, Resolves h.moduleGraph m name (.binding binding) := by
  induction names with
  | nil => exact ⟨[],.done,by simp⟩
  | cons name rest ih =>
    obtain ⟨res,head⟩ := total name (by simp)
    obtain ⟨kept,run,mem⟩ := ih fun s member => total s (List.mem_cons_of_mem _ member)
    cases res with
    | binding b =>
      refine ⟨name :: kept,.step (.resolveExport head) (run.bind_normal .done),?_⟩
      intro s
      by_cases eq : s = name
      · subst s
        exact iff_of_true (by simp) ⟨by simp,b,head⟩
      · simp [eq,mem]
    | missing | ambiguous =>
      refine ⟨kept,.step (.resolveExport head) (run.bind_normal .done),?_⟩
      intro s
      by_cases eq : s = name
      · subst s
        have noBinding : ¬ ∃ b, Resolves h.moduleGraph m name (.binding b) := by
          rintro ⟨b,ok⟩
          cases head.unique ok
        simp [mem,noBinding]
      · simp [eq,mem]

theorem cache_hit (stored : Executes δ h (.moduleNamespace m) h (.ok (some o))) :
    Runs δ h (getModuleNamespace r m) h (.ok o) := .step stored .done

theorem create_exact {mod : ModuleRecord}
    (found : h.modules m = some mod)
    (ready : mod.cyclic = true → mod.status ≠ .new ∧ mod.status ≠ .unlinked)
    (empty : mod.namespaceObject = none) (fresh : h.objects o = none)
    (exports : ExportedNames h.moduleGraph m names)
    (total : ∀ name ∈ names, ∃ result, Resolves h.moduleGraph m name result) :
    ∃ kept,
      let cached := (h.set o (moduleNamespaceCell r m kept)).setModule m
        {mod with namespaceObject := some o}
      Runs δ h (getModuleNamespace r m) cached (.ok o) ∧
      Runs δ cached (getModuleNamespace r m) cached (.ok o) ∧
      ∀ name, name ∈ sortModuleExports kept ↔ name ∈ names ∧
        ∃ binding, Resolves h.moduleGraph m name (.binding binding) := by
  obtain ⟨kept,run,mem⟩ := unambiguous_exact (δ := δ) total
  refine ⟨kept,?_⟩
  intro cached
  refine ⟨.step (.moduleNamespace found ready) ?_,?_,?_⟩
  · simp only [Program.bind,empty]
    exact .step (.exportedNames exports) (run.bind_normal
      (.step (.alloc fresh) (.step (.cacheNamespace found empty) .done)))
  · have stored : cached.modules m = some {mod with namespaceObject := some o} := by
      simp [cached,Heap.setModule]
    exact cache_hit (.moduleNamespace stored ready)
  · intro name
    exact (preserves_exports kept).mem_iff.trans (mem name)

theorem namespace_export
    (resolved : Executes δ h (.resolveExport m s) h (.ok (.binding ⟨target,.namespaceObject⟩)))
    (stored : Executes δ h (.moduleNamespace target) h (.ok (some o))) :
    Runs δ h (moduleNamespaceGet r m [s] s) h (.ok (.object o)) := by
  simp only [moduleNamespaceGet,List.contains_cons,beq_self_eq_true,Bool.true_or,↓reduceIte]
  exact .step resolved (.step stored .done)

theorem absent_target_environment
    (resolved : Executes δ h (.resolveExport m s) h (.ok (.binding ⟨target,.named localName⟩)))
    (empty : h.moduleEnv target = none) :
    Runs δ h (moduleNamespaceGet r m [s] s) h (.error (.fault .referenceError)) := by
  simp only [moduleNamespaceGet,List.contains_cons,beq_self_eq_true,Bool.true_or,↓reduceIte]
  refine .step resolved (.step .moduleEnv ?_)
  simp only [Program.bind,empty]
  exact .done

theorem read_live {kind : BindingKind} {v : Value}
    (resolved : Executes δ h (.resolveExport m s) h (.ok (.binding ⟨target,.named localName⟩)))
    (found : h.moduleEnv target = some env)
    (present : h.envs env = some (.module record))
    (direct : record.imports localName = none)
    (current : record.bindings localName = some ⟨kind,some v⟩) :
    Runs δ h (moduleNamespaceGet r m [s] s) h (.ok v) := by
  simp only [moduleNamespaceGet,List.contains_cons,beq_self_eq_true,Bool.true_or,↓reduceIte]
  refine .step resolved (.step .moduleEnv ?_)
  simp only [Program.bind,found]
  refine .loop (.stop (.step (.readEnv present) ?_)) .done
  simp only [Program.bind,bindingTarget,direct,current]
  exact .step .resolve .done

theorem uninitialized {kind : BindingKind}
    (resolved : Executes δ h (.resolveExport m s) h (.ok (.binding ⟨target,.named localName⟩)))
    (found : h.moduleEnv target = some env)
    (present : h.envs env = some (.module record))
    (direct : record.imports localName = none)
    (current : record.bindings localName = some ⟨kind,none⟩) :
    Runs δ h (moduleNamespaceGet r m [s] s) h (.error (.fault .referenceError)) := by
  simp only [moduleNamespaceGet,List.contains_cons,beq_self_eq_true,Bool.true_or,↓reduceIte]
  refine .step resolved (.step .moduleEnv ?_)
  simp only [Program.bind,found]
  refine .loop (.abrupt (.step (.readEnv present) ?_)) .done
  simp only [Program.bind,bindingTarget,direct,current]
  exact .step .resolve .done

def dispatch (r : Realm) : Dispatch where
  body := fun _ o c method => match c.flavor with
    | .moduleNamespace m names => moduleNamespaceBody r o c m names method
    | _ => none

theorem own_reads_live {v : Value} (found : h.objects o = some c)
    (flavor : c.flavor = .moduleNamespace m [s])
    (read : Runs (dispatch r) h (moduleNamespaceGet r m [s] s) h (.ok v)) :
    Runs (dispatch r) h (invoke o (.own (.str s))) h
      (.ok (some ⟨.data v true,true,false⟩)) := by
  refine .step (.invoke found (body := moduleNamespaceOwn o [s] s) ?_ ?_) .done
  · simp [dispatch,flavor,moduleNamespaceBody]
  simp only [moduleNamespaceOwn,List.contains_cons,beq_self_eq_true,Bool.true_or,↓reduceIte]
  refine .step (.invoke found (body := moduleNamespaceGet r m [s] s) ?_ read) .done
  simp [dispatch,flavor,moduleNamespaceBody]

theorem define_reads_even_before_rejecting {e : Abrupt} (found : h.objects o = some c)
    (flavor : c.flavor = .moduleNamespace m [s])
    (failed : Runs (dispatch r) h (moduleNamespaceGet r m [s] s) h (.error e)) :
    Runs (dispatch r) h (invoke o (.defineOwn (.str s) {configurable := some true}))
      h (.error e) := by
  refine .step (.invoke found (body := moduleNamespaceDefine o s {configurable := some true}) ?_ ?_) .done
  · simp [dispatch,flavor,moduleNamespaceBody]
  refine .step (response := .error e) (.invoke found (body := moduleNamespaceOwn o [s] s) ?_ ?_) .done
  · simp [dispatch,flavor,moduleNamespaceBody]
  simp only [moduleNamespaceOwn,List.contains_cons,beq_self_eq_true,Bool.true_or,↓reduceIte]
  refine .step (.invoke found (body := moduleNamespaceGet r m [s] s) ?_ failed) .done
  simp [dispatch,flavor,moduleNamespaceBody]

/-- Two ordinary property reads on the very same namespace object, on
either side of an assignment made by the exporting module. -/
theorem observes_assignment {before : Value} (after : Value)
    (obj : h.objects o = some c) (flavor : c.flavor = .moduleNamespace m [s])
    (resolved : Resolves h.moduleGraph m s (.binding ⟨target,.named localName⟩))
    (found : h.moduleEnv target = some env)
    (present : h.envs env = some (.module record))
    (direct : record.imports localName = none)
    (current : record.bindings localName = some ⟨.mutableBinding false,some before⟩) :
    ∃ h', Runs (dispatch r) h (do
      let a ← invoke o (.get (.str s) (.object o))
      setMutableBinding env localName after true
      let b ← invoke o (.get (.str s) (.object o))
      return (a,b)) h' (.ok (before,after)) := by
  let record' : ModuleEnv :=
    {record with toDeclarative := record.put localName (some ⟨.mutableBinding false,some after⟩)}
  let h' := {h with envs := fun i => if i = env then some (.module record') else h.envs i, envsBounded := h.envsBounded.update env (.module record')}
  have present' : h'.envs env = some (.module record') := by simp [h']
  have current' : record'.bindings localName = some ⟨.mutableBinding false,some after⟩ := by
    simp [record',Declarative.put]
  have dispatchGet : (dispatch r).body h.contexts o c (.get (.str s) (.object o)) =
      some (moduleNamespaceGet r m [s] s) := by simp [dispatch,flavor,moduleNamespaceBody]
  refine ⟨h', .step (.invoke obj dispatchGet
    (read_live (.resolveExport resolved) found present direct current)) ?_⟩
  refine .step (.readEnv present) ?_
  simp only [Program.bind,bindingTarget,direct,Declarative.setMutable,current]
  refine .step (.writeEnv present) ?_
  exact .step (.invoke obj dispatchGet
    (read_live (h := h') (.resolveExport resolved) found present' direct current')) .done

open Checks.ModuleResolution

theorem z_survives_missing : Resolves conflictGraph rootId z (.binding ⟨right,.named z⟩) := by
  refine ⟨[(rootId,z)],.stars rfl ?_⟩
  exact .next rfl (.finish rfl) rfl (.next rfl (.finish rfl) rfl .done)

/-- An ambiguous export remains in GetExportedNames but does not appear
in the namespace. The subsequent request reuses the same object. -/
theorem create_then_reuse {mod : ModuleRecord}
    (graph : h.moduleGraph = conflictGraph)
    (found : h.modules rootId = some mod)
    (ready : mod.cyclic = true → mod.status ≠ .new ∧ mod.status ≠ .unlinked)
    (empty : mod.namespaceObject = none) (fresh : h.objects o = none) :
    let cached := (h.set o (moduleNamespaceCell r rootId [y,z])).setModule rootId
      {mod with namespaceObject := some o}
    Runs δ h (getModuleNamespace r rootId) cached (.ok o) ∧
      Runs δ cached (getModuleNamespace r rootId) cached (.ok o) := by
  intro cached
  have names : ExportedNames h.moduleGraph rootId [x,y,z] := graph.symm ▸ exports_include_conflicts
  have xr : Resolves h.moduleGraph rootId x .ambiguous := graph.symm ▸ ambiguous_x
  have yr : Resolves h.moduleGraph rootId y (.binding ⟨left,.named y⟩) := graph.symm ▸ y_survives_missing
  have zr : Resolves h.moduleGraph rootId z (.binding ⟨right,.named z⟩) := graph.symm ▸ z_survives_missing
  constructor
  · refine .step (.moduleNamespace found ready) ?_
    simp only [Program.bind,empty]
    exact .step (.exportedNames names) (.step (.resolveExport xr) (.step (.resolveExport yr)
      (.step (.resolveExport zr) (.step (.alloc fresh) (.step (.cacheNamespace found empty) .done)))))
  · have stored : cached.modules rootId = some {mod with namespaceObject := some o} := by
      simp [cached,Heap.setModule]
    exact .step (.moduleNamespace stored ready) .done

end Checks.ModuleNamespace
