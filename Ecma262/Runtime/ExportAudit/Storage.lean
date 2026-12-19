module

public import Ecma262.Runtime.ExportAudit.Resolution

@[expose] public section

namespace Ecma262.Runtime.ExportAudit
open Grammar SourceCode ScriptSyntax

variable {δ : Dispatch} {r : Realm} {h final : Heap} {id : ModuleId}
    {src : Source} {host : Option Nat} {opts : Options} {record : ModuleRecord}

/-- A static witness for one source text module record. The article list
is in source order. Its semantic analysis and translation are checked
against the same tree that survived the source-level early errors. -/
def Generated (r : Realm) (src : Source) (host : Option Nat) (opts : Options)
    (record : ModuleRecord) : Prop :=
  ∃ tree xs code, Accepted .module (sourceFeatures r opts) src tree ∧ Document tree xs ∧
    Translation r opts tree xs code ∧ record = SourceSuccess.record r host tree code

theorem success (run : Runs δ h (parseModule r src host opts) final (.ok id)) :
    h.modules id = none ∧ ∃ record, final.modules id = some record ∧
      Generated r src host opts record := by
  obtain ⟨tree,code,ok,translated,fresh,stored⟩ := SourceSuccess.module_code run
  obtain ⟨xs,doc⟩ := module_text ok.parsed
  exact ⟨fresh,_,stored,tree,xs,code,ok,doc,(compile_iff doc).mp translated,rfl⟩

/-- The converse constructs the actual run. Its only heap effect is
allocation of the module at the supplied fresh index. -/
theorem Generated.store (gen : Generated r src host opts record) (fresh : h.modules id = none) :
    Runs δ h (parseModule r src host opts) (h.setModule id record) (.ok id) := by
  obtain ⟨tree,xs,code,ok,doc,translated,rfl⟩ := gen
  apply SourceRejection.afterAccepted (next := SourceRejection.afterModule r opts host) ok
  unfold SourceRejection.afterModule
  rw [translated.compile doc]
  exact .step (.newModule fresh) .done

theorem stored_iff :
    (∃ final, Runs δ h (parseModule r src host opts) final (.ok id) ∧
      final.modules id = some record) ↔ h.modules id = none ∧ Generated r src host opts record := by
  constructor
  · rintro ⟨_,run,stored⟩
    obtain ⟨fresh,_,eq,gen⟩ := success run
    rw [stored] at eq
    cases eq
    exact ⟨fresh,gen⟩
  · rintro ⟨fresh,gen⟩
    exact ⟨_,gen.store fresh,by simp [Heap.setModule]⟩

theorem sourceStored_iff :
    (∃ final, Runs δ h (parseSourceModule r (.points src) host opts) final (.ok (.ok id)) ∧
      final.modules id = some record) ↔ h.modules id = none ∧ Generated r src host opts record := by
  constructor
  · rintro ⟨_,run,stored⟩
    exact (stored_iff (δ := δ)).mp ⟨_,SourceSuccess.reported run,stored⟩
  · rintro ⟨fresh,gen⟩
    exact ⟨_,Runs.bind_normal (gen.store (δ := δ) fresh).capture .done,by simp [Heap.setModule]⟩

end Ecma262.Runtime.ExportAudit
