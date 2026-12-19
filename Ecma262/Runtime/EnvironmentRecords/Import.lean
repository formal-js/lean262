module

public import Ecma262.Runtime.EnvironmentRecords.Interface

@[expose] public section

namespace Ecma262.Runtime.EnvironmentRecords

variable {h after : Heap} {δ : Dispatch} {i j : EnvId} {m target : ModuleEnv}
    {sourceName localName : JSString} {modId : ModuleId}

/-- Installing an import creates an initialized immutable indirection.
The referring record does not store a copy of the exported value. -/
theorem install_import (here : h.envs i = some (.module m))
    (free : m.hasBinding localName = false) :
    Runs δ h (createImportBinding i localName modId sourceName) after out ↔
      after = store h i (.module (m.createImportBinding localName modId sourceName free)) ∧
      out = .ok () := by
  simp only [createImportBinding,bind,read_at here,dite_eq_left free]
  exact write_iff here

theorem imported_slots (free : m.hasBinding localName = false) :
    let result := m.createImportBinding localName modId sourceName free
    result.imports localName = some ⟨modId,sourceName⟩ ∧
    result.hasBinding localName = true ∧ result.toDeclarative = m.toDeclarative ∧
    ∀ n, n ≠ localName → result.imports n = m.imports n := by
  simp only [ModuleEnv.createImportBinding,ModuleEnv.hasBinding]
  refine ⟨by simp,by simp,trivial,?_⟩
  intro n diff
  simp [diff]

theorem import_immutable (here : h.envs i = some (.module m))
    (alias : m.imports localName = some link) :
    Runs δ h (setMutableBinding i localName v true) after out ↔
      after = h ∧ out = .error (.fault .typeError) := by
  simp only [setMutableBinding,bind,read_at here,import_target alias]
  exact finish_iff

theorem import_waiting (here : h.envs i = some (.module m))
    (alias : m.imports localName = some link) (empty : h.moduleEnv link.targetModule = none) :
    Runs δ h (getBindingValue i localName true) after out ↔
      after = h ∧ out = .error (.fault .referenceError) := by
  rw [read_value_iff]
  have route := import_target alias
  constructor
  · intro proof
    cases proof <;> grind
  · rintro ⟨rfl,rfl⟩
    exact .absent here route empty

/-- A change to an exported mutable binding is observed through a
previously installed import. No module is re-linked between reads. -/
theorem live_update (here : h.envs i = some (.module m))
    (alias : m.imports localName = some ⟨modId,sourceName⟩)
    (live : h.moduleEnv modId = some j) (distinct : i ≠ j)
    (there : h.envs j = some (.module target))
    (direct : target.imports sourceName = none)
    (slot : target.bindings sourceName = some ⟨.mutableBinding deletable,some old⟩)
    (newValue : Value) (δ : Dispatch) :
    Runs δ h (getBindingValue i localName true) h (.ok old) ∧
      ∃ changed, Runs δ h (setMutableBinding j sourceName newValue true) changed (.ok ()) ∧
        changed.envs i = some (.module m) ∧
        Runs δ changed (getBindingValue i localName true) changed (.ok newValue) := by
  let c := Container.module target
  let d := target.toDeclarative
  let updated := d.put sourceName (some ⟨.mutableBinding deletable,some newValue⟩)
  let changed := store h j (c.embed updated)
  have record : h.envs j = some (c.embed d) := there
  have free : c.unlinked sourceName := direct
  have present : d.hasBinding sourceName := by simp [d,Declarative.hasBinding,slot]
  have wrote : updated.bindings sourceName = some ⟨.mutableBinding deletable,some newValue⟩ := by
    simp [updated,Declarative.put]
  have still : changed.envs i = some (.module m) := (elsewhere distinct).trans here
  refine ⟨(read_import here alias live).mpr
    (read_value_iff.mpr (.direct record (Container.routes free present) slot)),
    changed,?_,still,?_⟩
  · rw [Container.set_iff record free present]
    simp only [Declarative.setMutable,d,slot]
    exact ⟨rfl,trivial⟩
  · have has : updated.hasBinding sourceName := by simp [Declarative.hasBinding,wrote]
    apply (read_import still alias (show changed.moduleEnv modId = some j from live)).mpr
    exact read_value_iff.mpr (.direct at_store (Container.routes free has) wrote)

end Ecma262.Runtime.EnvironmentRecords
