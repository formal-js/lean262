module

public import Ecma262.Runtime.ExportAudit.Translation
public import Ecma262.Runtime.SourceRejection

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExportAudit
open Grammar ModuleResolution

/-- In the representation consumed by GetExportedNames and ResolveExport
no table may contain a record intended for one of the other two tables. -/
def encode (s : SourceEntries) : ExportPartition :=
  { localEntries := s.locals.map fun (name,ext) => .localBinding name ext
    indirectEntries := s.indirect.map fun (q,imp,ext) => .indirect q imp ext
    starEntries := s.stars.map .star }

private theorem mapM_left {f : α → β} {g : β → Option α}
    (inv : ∀ a, g (f a) = some a) (xs : List α) :
    (xs.map f).mapM g = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.mapM_cons,inv,ih]
    rfl

theorem encode_valid (s : SourceEntries) : sourceEntries (encode s) = some s := by
  unfold sourceEntries encode
  dsimp only
  rw [mapM_left (by intro a; cases a; rfl),mapM_left (by intro a; rcases a with ⟨_,_,_⟩; rfl),
      mapM_left (by intro a; rfl)]
  rfl

variable {imports : List ImportEntry} {exports : List ExportEntry}
  {a p : ExportPartition} {r : Realm} {host : Option Nat} {tree : Node} {code : ModuleBody.Code}

private theorem Scan.wellFormed (scan : Scan imports exports a p) (s : SourceEntries)
    (eq : a = encode s) : ∃ t, p = encode t := by
  induction scan generalizing s with
  | endOfList => exact ⟨s,eq⟩
  | @keep name _ _ _ external _ _ ih =>
    apply ih {s with locals := s.locals ++ [(name,external)]}
    simp [eq,encode]
  | @rewrite entry _ _ _ external _ _ ih =>
    apply ih {s with indirect := s.indirect ++ [(entry.request,entry.importName,external)]}
    simp [eq,encode]
  | @indirect _ _ _ request imp external _ ih =>
    apply ih {s with indirect := s.indirect ++ [(request,imp,external)]}
    simp [eq,encode]
  | @star _ _ _ request _ ih =>
    apply ih {s with stars := s.stars ++ [request]}
    simp [eq,encode]

theorem Scan.resolvable (scan : Scan imports exports {} p) :
    ∃ s, p = encode s ∧ sourceEntries p = some s := by
  obtain ⟨s,rfl⟩ := scan.wellFormed ⟨[],[],[]⟩ rfl
  exact ⟨s,rfl,encode_valid s⟩

/-- The module stores the original declarations and reconstructs the three
tables for each resolver lookup, retaining any subsequently loaded modules. -/
theorem view_iff (loaded : List LoadedModuleRequest)
    (unique : (importedLocalNames code.entries.imports).Nodup) :
    ({SourceSuccess.record r host tree code with loaded}).view = .source p loaded ↔
      Scan code.entries.imports code.entries.exports {} p := by
  change ModuleView.source (partitionExports _ _) loaded = _ ↔ _
  rw [ModuleView.source.injEq,partition_iff unique]
  simp

theorem fresh_record (r : Realm) (host : Option Nat) (tree : Node) (code : ModuleBody.Code) :
    let m := SourceSuccess.record r host tree code
    m.realm = r ∧ m.hostDefined = host ∧ m.requests = code.entries.requests ∧
    m.hasTLA = containsSymbol tree (.terminal "await") ∧ m.cyclic = true ∧
    m.status = .new ∧ m.environment = none ∧ m.namespaceObject = none ∧ m.context = none ∧
    m.importMeta = none ∧ m.loaded = [] ∧ m.dfsAncestorIndex = none ∧ m.cycleRoot = none ∧
    m.asyncEvaluationOrder = .unset ∧ m.topLevelCapability = none ∧
    m.asyncParentModules = [] ∧ m.pendingAsyncDependencies = none ∧ m.evaluationError = none := by
  repeat first | constructor | rfl

end Ecma262.Runtime.ExportAudit
