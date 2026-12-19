module

public import Ecma262.Runtime.ExportAudit.Scope
public import Ecma262.Runtime.ExportAudit.Bindings
public import Ecma262.Runtime.ExportAudit.Storage
public import Ecma262.Runtime.ImportAudit.Restore

@[expose] public section

namespace Ecma262.Runtime.ExportAudit
open Grammar SourceCode ScriptSyntax ModuleResolution

variable {δ : Dispatch} {r : Realm} {h final : Heap} {id : ModuleId}
    {src : Source} {host : Option Nat} {opts : Options} {record : ModuleRecord}
    {tree : Node} {code : ModuleBody.Code} {xs : List Article}

/-- For accepted modules, uniqueness of the local names of imports
is a consequence of the grammar's lexical early errors. No uniqueness
assumption is needed from the caller of this equivalence. -/
theorem Translation.view (ok : Accepted .module (sourceFeatures r opts) src tree)
    (doc : Document tree xs) (tr : Translation r opts tree xs code)
    (loaded : List LoadedModuleRequest) (p : ExportPartition) :
    ({SourceSuccess.record r host tree code with loaded}).view = .source p loaded ↔
      Scan code.entries.imports code.entries.exports {} p :=
  view_iff loaded (ImportAudit.nodup ok (doc.assembly_iff.mpr tr.assembled))

/-- Characterization of records read by the module resolver. It retains
the checked declarations, the two early-error name lists, the executable
bodies, the exact local/import/star scan and its typed resolver input. -/
def SourceRecord (r : Realm) (src : Source) (host : Option Nat) (opts : Options)
    (record : ModuleRecord) (s : SourceEntries) : Prop :=
  ∃ tree xs code, Accepted .module (sourceFeatures r opts) src tree ∧ Document tree xs ∧
    Translation r opts tree xs code ∧ record = SourceSuccess.record r host tree code ∧
    Scan code.entries.imports code.entries.exports {} (encode s)

theorem record_iff (s : SourceEntries) :
    Generated r src host opts record ∧ record.view = .source (encode s) [] ↔
      SourceRecord r src host opts record s := by
  constructor
  · rintro ⟨⟨tree,xs,code,ok,doc,tr,rfl⟩,view⟩
    exact ⟨tree,xs,code,ok,doc,tr,rfl,(tr.view (host := host) ok doc [] _).mp view⟩
  · rintro ⟨tree,xs,code,ok,doc,tr,rfl,scan⟩
    exact ⟨⟨tree,xs,code,ok,doc,tr,rfl⟩,(tr.view (host := host) ok doc [] _).mpr scan⟩

theorem Generated.resolvable (gen : Generated r src host opts record) :
    ∃ s, SourceRecord r src host opts record s ∧ record.view = .source (encode s) [] ∧
      sourceEntries (encode s) = some s := by
  obtain ⟨tree,xs,code,ok,doc,tr,rfl⟩ := gen
  have scan := partition_scan code.entries.imports code.entries.exports
  obtain ⟨s,eq,_⟩ := scan.resolvable
  rw [eq] at scan
  exact ⟨s,⟨tree,xs,code,ok,doc,tr,rfl,scan⟩,
    (tr.view (host := host) ok doc [] _).mpr scan,encode_valid _⟩

/-- Both directions of ParseModule for a proposed module identity,
source record and resolver tables. A successful run cannot bypass the
grammar or any early error. The converse constructs a run allocating
that same record at the supplied fresh identity. -/
theorem parse_iff (s : SourceEntries) :
    (∃ final, Runs δ h (parseSourceModule r (.points src) host opts) final (.ok (.ok id)) ∧
      final.modules id = some record ∧ record.view = .source (encode s) []) ↔
      h.modules id = none ∧ SourceRecord r src host opts record s := by
  rw [← record_iff,← and_assoc,← sourceStored_iff (δ := δ)]
  constructor
  · rintro ⟨final,run,stored,view⟩
    exact ⟨⟨final,run,stored⟩,view⟩
  · rintro ⟨⟨final,run,stored⟩,view⟩
    exact ⟨final,run,stored,view⟩

theorem source_success
    (run : Runs δ h (parseSourceModule r (.points src) host opts) final (.ok (.ok id))) :
    h.modules id = none ∧ ∃ recd s, final.modules id = some recd ∧
      SourceRecord r src host opts recd s ∧ recd.view = .source (encode s) [] ∧
      sourceEntries (encode s) = some s := by
  obtain ⟨fresh,recd,stored,gen⟩ := success (SourceSuccess.reported run)
  obtain ⟨s,proof,view,parsed⟩ := gen.resolvable
  exact ⟨fresh,recd,s,stored,proof,view,parsed⟩

end Ecma262.Runtime.ExportAudit
