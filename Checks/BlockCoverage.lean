import Ecma262.Runtime.SourceDecision.Blocks.Run
import Ecma262.Runtime.EnvironmentRecords.Frame
import Checks.Installation
import Ecma262.Runtime.SourceDecision.Blocks
import Checks.SourceAgreement

namespace Checks.BlockCoverage
open Ecma262 Ecma262.Runtime Ecma262.Grammar
open SourceAgreement

theorem nested (p : Conformance.Profile) (depth count budget : Nat) :
    @decide _ (SourceDecision.decideBoth p (Checks.SourceAgreement.nested depth count) budget) = true :=
  (@decide_eq_true_iff _ (SourceDecision.decideBoth p _ budget)).mpr (SourceDecision.Blocks.coverage p
    (Checks.SourceAgreement.nested_alphabet depth count))

theorem unbalanced (p : Conformance.Profile) (n : Nat) :
    SourceDecision.Both p (125 :: List.replicate n 123) := by
  apply SourceDecision.Blocks.coverage
  intro point mem
  rcases List.mem_cons.mp mem with rfl | tail
  · decide
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp tail
  decide

open BlockText RealmLayout RealmStages SourceCode

theorem any_nesting (depth count : Nat) :
    Balanced (Checks.SourceAgreement.nested depth count) := by
  induction depth with
  | zero =>
    simp only [Checks.SourceAgreement.nested,List.replicate_zero,List.nil_append,List.append_nil]
    induction count with
    | zero => exact .nil
    | succ n ih => rw [List.replicate_succ']; exact .semi ih
  | succ n ih =>
    have h := Balanced.block .nil ih
    unfold Checks.SourceAgreement.nested at *
    rw [List.replicate_succ,List.replicate_succ']
    simpa only [List.nil_append,List.cons_append,List.append_assoc] using h

theorem supply {program : Program α} (run : Runs δ Checks.RealmLayout.empty program h out) :
    BlockExecution.Supply h := by
  obtain ⟨k,eq⟩ := EnvironmentRecords.frame run
  exact fun n => ⟨⟨max n k⟩,Nat.le_max_left n k,eq _ (Nat.le_max_right n k)⟩

/-- Start from the empty heap, initialize both the core and the default
host, then run the host's actual Script pipeline. -/
theorem initialized (p : Policies) (web : p.browser = true → p.web.enabled = true)
    (src : Source) (only : ∀ x ∈ src, Mark x) :
    let r := realm p
    let profile := Installation.profile r web
    ∃ a b : State, Bootstrapped r Checks.RealmLayout.empty {} .concurrent a b ∧
      ((∃ final, Runs profile.dispatch b.heap (Runner.script r (.points src) none profile.opts)
        final (.ok (.ok (.normal (some .undefined))))) ↔ Balanced src) ∧
      ((∃ t, Accepted .module profile.features src t) ↔ Balanced src) := by
  intro r profile
  obtain ⟨a,b,boot,_,_,_,_,scripts,_⟩ := Checks.RealmAudit.installation p
  have slot : b.heap.scripts 0 = none := by rw [scripts]
  exact ⟨a,b,boot,SourceDecision.Blocks.execution_iff profile only slot (supply boot.run) none,
    SourceDecision.Blocks.accepted_iff_balanced r .module profile.features (.inr rfl) only⟩

end Checks.BlockCoverage
