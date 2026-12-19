module

public import Ecma262.Runtime.ExpressionCoverage.Total.Modules
public import Ecma262.Runtime.StatementAudit.FragmentSource
public import Ecma262.Runtime.Installation

@[expose] public section

namespace Ecma262.Runtime.SourceTotal
open Grammar Conformance SourceCode ExpressionCoverage.Total SourceDecision

/-- No compiler-success assumption, syntactic fragment test or bound on the
size or depth of the source. Acceptance includes the specified static checks. -/
theorem coverage (p : Profile) : SourceRejection.Coverage p where
  scriptAgreement := SourceAgreement.agreement _ _
  moduleAgreement := SourceAgreement.agreement _ _
  scripts ok := Scripts.translated ok
  modules ok := Modules.translated ok

theorem no_gap (p : Profile) (src : Source) (budget : Nat) :
    SourceCoverage.translationGap p src budget = false :=
  (SourceCoverage.gap_free_iff p budget).mpr (coverage p) src

theorem checker (p : Profile) (src : Source) (budget : Nat) :
    @decide _ (decideBoth p src budget) = true :=
  (@decide_eq_true_iff _ (decideBoth p src budget)).mpr ((coverage_iff p).mp (coverage p) src)

theorem support (p : Profile) (ext : Extensions) {h : Heap} {o : ObjectId} {s : Nat} {m : ModuleId}
    (obj : h.objects o = none) (sid : h.scripts s = none) (mid : h.modules m = none) :
    SourceSupport p ext h :=
  SourceRejection.sourceSupport (coverage p) ext obj sid mid

theorem check_tree (p : Profile) (src : Source) (budget : Nat) (entry : Entry) (b : Bool)
    (test : Node → Bool) (all : ∀ n, Accepted entry p.features src n → test n = true) :
    SourceTest.checkTree entry test p.features src budget = some b ↔
    (∃ n, Accepted entry p.features src n) ∧ b = true := by
  rw [SourceTest.check_some]
  constructor
  · rintro ⟨n,ok,h⟩
    exact ⟨⟨n,ok⟩,h.symm.trans (all n ok)⟩
  · rintro ⟨⟨n,ok⟩,rfl⟩
    exact ⟨n,ok,all n ok⟩

/-- Both structural tests compute their own result, independently of
compilation. Their negative-on-accepted branches are unreachable. -/
theorem script (p : Profile) (src : Source) (budget : Nat) (b : Bool) :
    StatementAudit.Fragment.checkSource p.features src budget = some b ↔
      (∃ n, Accepted .script p.features src n) ∧ b = true :=
  check_tree p src budget .script b _ (fun _ h => Scripts.covers h)

theorem moduleSource (p : Profile) (src : Source) (budget : Nat) (b : Bool) :
    ModuleCoverage.Fragment.checkSource p.features src budget = some b ↔
      (∃ n, Accepted .module p.features src n) ∧ b = true :=
  check_tree p src budget .module b _ (fun _ h => Modules.covers h)

open RealmStages

theorem installation (web : r.browser = true → r.options.web.enabled = true)
    (run : Bootstrapped r h {} .concurrent a b)
    (owner : RealmAudit.Index.AllOwned r b.heap)
    (modules : b.heap.modules = fun _ => none) (scripts : b.heap.scripts = fun _ => none)
    (checked : Runtime.Installation.test r b.heap = true) :
    Conformance.Installation (Runtime.Installation.profile r web) {} (stageDispatch r) none h b.heap :=
  Runtime.Installation.standard web (coverage _) run owner modules scripts checked

end Ecma262.Runtime.SourceTotal
