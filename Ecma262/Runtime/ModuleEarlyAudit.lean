module

public import Ecma262.Runtime.ModuleEarlyAuditLoading
public import Ecma262.Runtime.HostLayer.Fields.Loading
public import Ecma262.Runtime.ModuleEarlyAuditTables
public import Ecma262.Runtime.ModuleEarlyAuditAssignment

@[expose] public section

namespace Ecma262.Runtime.ModuleEarlyAudit
open Grammar SourceCode Grammar.ModuleEarlyAudit ImportAudit ExportAudit

variable {m : ModuleSyntax} {tree : Node} {p : ExportPartition}

structure Tables (tree : Node) (m : ModuleSyntax) (p : ExportPartition) : Prop where
  raw : moduleSyntax tree = .ok m
  requests : Requests m
  imported : (importedLocalNames m.imports).Nodup
  syntaxNames : ExportAudit.Checked tree m
  supported : Targets m p
  exhaustive : (named p).Perm m.exportedNames
  distinct : (named p).Nodup

theorem Tables.noOverlap (ok : Tables tree m p) :
    ∀ x ∈ p.localEntries.filterMap ExportEntry.exportName,
      x ∉ p.indirectEntries.filterMap ExportEntry.exportName :=
  fun x left right => (List.nodup_append.mp ok.distinct).2.2 x left x right rfl

theorem Tables.local_declared (ok : Tables tree m p)
    (mem : ExportEntry.localBinding src dst ∈ p.localEntries) :
    src ∉ importedLocalNames m.imports ∧
      ∃ lex vars, lexicallyDeclaredNames tree = .ok lex ∧ varDeclaredNames tree = .ok vars ∧
        ((src ∈ lex ∧ src ∉ vars) ∨ (src ∈ vars ∧ src ∉ lex)) := by
  obtain ⟨_,_,eq,declared,fresh⟩ := ok.supported.bound _ mem
  cases eq
  obtain ⟨lex,vars,hl,hv,names⟩ := ok.syntaxNames
  refine ⟨fresh,lex,vars,hl,hv,?_⟩
  rcases names.declared _ declared with left|right
  · exact .inl ⟨left,names.disjoint _ left⟩
  · exact .inr ⟨right,fun left => names.disjoint _ left right⟩

/-- No ModuleBody compilation or host load assumption. Includes syntax
with arbitrary mixed imports, exports, declarations and statements. -/
theorem accepted (ok : Accepted .module features src tree) :
    ∃ m, Tables tree m (partitionExports m.imports m.exports) := by
  obtain ⟨rs,layout⟩ := fromText ok.parsed
  obtain ⟨m,stat,check⟩ := validateNames (topLevel ok)
  have imp := layout.imports (topLevel ok) stat
  have names := checked_iff.mp check
  have scan := partition_scan m.imports m.exports
  have keys : (named (partitionExports m.imports m.exports)).Perm m.exportedNames := by
    simpa only [show named {} = [] from rfl,List.nil_append,ModuleSyntax.exportedNames] using perm scan
  refine ⟨m,stat,imp.requests,imp.distinct,names,targets imp.requests scan (covered layout stat)
    ⟨by simp,by simp,by simp⟩,keys,?_⟩
  obtain ⟨_,_,_,_,rules⟩ := names
  exact keys.nodup_iff.mpr rules.external

/-- The actual resolver view installed by a successful ParseModule
has the same properties as the partition proved above. -/
theorem stored {id : ModuleId} (run : Runs δ h (parseSourceModule r text host opts) final (.ok (.ok id))) :
    h.modules id = none ∧ ∃ tree m record p,
      Accepted .module (sourceFeatures r opts) text.pointsOf tree ∧
      final.modules id = some record ∧ record.code = .source tree m (ModuleBody.containsAwait tree) ∧
      record.requests = m.requests ∧ record.loaded = [] ∧ Cache record.loaded ∧
      record.view = .source p [] ∧ Tables tree m p := by
  obtain ⟨fresh,tree,rs,m,ok,entries,stored⟩ := ImportAudit.success run
  obtain ⟨_,props⟩ := accepted ok
  cases Except.ok.inj (entries.parsed.symm.trans props.raw)
  exact ⟨fresh,tree,m,_,_,ok,stored,rfl,rfl,rfl,Cache.empty,rfl,props⟩

/-- Static requests extracted from an accepted module meet the cache
invariant's key precondition. On either kind of actual completion, all
earlier successful resolutions survive, even after a failed delivery. -/
theorem Tables.recorded {i : ModuleId} {record : ModuleRecord}
    (ok : Tables tree m p) (mem : req ∈ m.requests)
    (live : h.modules i = some record) (cache : Cache record.loaded)
    (done : Runs δ h (checkModuleCompletion i req result) final (.ok ())) :
    ∃ updated, final.modules i = some updated ∧ updated.code = record.code ∧
      Cache updated.loaded ∧ getImportedModule updated.loaded req = result.toOption ∧
      ∀ q dst, getImportedModule record.loaded q = some dst →
        getImportedModule updated.loaded q = some dst := by
  obtain ⟨old,loaded,failed,prior,_,step,rfl,_⟩ := HostLayer.Fields.recorded done
  cases Option.some.inj (prior.symm.trans live)
  exact ⟨{record with loaded,failedRequests := failed},by simp [Heap.setModule],rfl,
    cache.complete (ok.requests.canonical _ mem).unique step⟩

/-- For a loaded module, cache hits on the finite request list suffice
for every imported local and every indirect or star export, including
the rewritten namespace case. No order of host delivery is assumed. -/
theorem Tables.ready (ok : Tables tree m p) (cache : Cache loaded)
    (seen : ∀ req ∈ m.requests, (ModuleLoading.target? loaded req).isSome) :
    (∀ entry ∈ m.imports, ∃ dst, getImportedModule loaded entry.request = some dst) ∧
    (∀ q src dst, ExportEntry.indirect q src dst ∈ p.indirectEntries →
      ∃ target, getImportedModule loaded q = some target) ∧
    (∀ q, ExportEntry.star q ∈ p.starEntries → ∃ target, getImportedModule loaded q = some target) := by
  have hit : ∀ q ∈ m.requests, ∃ target, getImportedModule loaded q = some target := by
    intro q mem
    rw [cache.lookup]
    exact Option.isSome_iff_exists.mp (seen _ mem)
  refine ⟨fun _ mem => hit _ (ok.requests.present _ mem),?_,?_⟩
  · intro q src dst mem
    obtain ⟨_,_,_,eq,found⟩ := ok.supported.routed _ mem
    cases eq
    exact hit _ found
  · intro q mem
    obtain ⟨_,eq,found⟩ := ok.supported.stars _ mem
    cases eq
    exact hit _ found

end Ecma262.Runtime.ModuleEarlyAudit
