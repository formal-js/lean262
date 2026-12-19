module

public import Ecma262.Runtime.SourceAgreement.Theorem
public import Ecma262.Runtime.ModuleCoverage.Header
public import Ecma262.Runtime.StatementAudit.Children

@[expose] public section

namespace Ecma262.Runtime.SourceCoverage
open Grammar SourceCode Conformance SourceAgreement

/-- Remaining obligations for the source-support portion of conformance.
The only translation hypotheses concern individual script and module
items. They require no whole-program translation assumption. -/
theorem coverage (p : Profile)
    (script : ∀ {src n}, Accepted .script p.features src n →
      StatementAudit.ChildSupport p.realm p.opts n)
    (modules : ∀ {src n}, Accepted .module p.features src n →
      ModuleCoverage.localSupport p.realm p.opts n) : SourceRejection.Coverage p where
  scriptAgreement := agreement _ _
  moduleAgreement := agreement _ _
  scripts ok := StatementAudit.translation_of_children ok (script ok)
  modules ok := ModuleCoverage.translation ok (modules ok)

open SourceDecision

/-- Only the translation gap case can witness failure of Coverage.
An unresolved source remains unresolved and raises no acceptance
obligation. The CLI reports it separately from rejection. -/
def gap {compile : Node → Except ε α} : SourceDecision.Result entry f src compile → Bool
  | .gap .. => true
  | _ => false

theorem gap_iff {compile : Node → Except ε α} (result : SourceDecision.Result entry f src compile) :
    gap result = true ↔ ∃ t, Accepted entry f src t ∧ ¬∃ body, compile t = .ok body := by
  cases result with
  | verified _ _ ok =>
    exact ⟨by intro h; contradiction,fun ⟨_,good,bad⟩ => (bad (ok.2 good)).elim⟩
  | rejectedSource no _ | unresolved _ _ no _ =>
    exact ⟨by intro h; contradiction,fun ⟨_,good,_⟩ => (no _ good).elim⟩
  | conflict _ _ good parsed bad =>
    obtain ⟨e,l⟩ := agreement _ _ _ good parsed
    rcases bad with invalid|⟨n,m,h⟩
    · exact (e invalid).elim
    · exact (l n m h).elim
  | gap _ ok bad => exact ⟨fun _ => ⟨_,ok,bad⟩,fun _ => rfl⟩

theorem gap_free {compile : Node → Except ε α} (result : SourceDecision.Result entry f src compile) :
    gap result = false ↔ WellTranslated entry f src compile := by
  rw [← Bool.not_eq_true,gap_iff]
  constructor
  · intro none t ok
    exact Classical.byContradiction fun bad => none ⟨t,ok,bad⟩
  · rintro done ⟨t,ok,bad⟩
    exact bad (done ok)

def translationGap (p : Profile) (src : Source) (budget := 200000) :=
  gap (Internal.once fixed .script p.features src (scripts p) budget) ||
  gap (Internal.once fixed .module p.features src (modules p) budget)

theorem gap_free_iff (p : Profile) (budget : Nat) :
    (∀ src, translationGap p src budget = false) ↔ SourceRejection.Coverage p := by
  simp only [translationGap,Bool.or_eq_false_iff,gap_free]
  exact ⟨fun h => ⟨agreement _ _,agreement _ _,fun {src _} ok => (h src).1 ok,
    fun {src _} ok => (h src).2 ok⟩,fun h _ => ⟨h.scripts,h.modules⟩⟩

end Ecma262.Runtime.SourceCoverage
