import Checks.RealmAudit
import Ecma262.Runtime.Installation

namespace Checks.Installation
open Ecma262 Ecma262.Runtime Ecma262.Runtime.RealmLayout Ecma262.Runtime.RealmStages
open Ecma262.Runtime.StandardObjects Checks.RealmLayout

/-- Kernel-checked initialization, optional properties, extension
restrictions, and the exact remaining condition for Installation.
Coverage quantifies over syntax only and has no heap or run premises. -/
theorem default_host (p : Policies) (web : p.browser = true → p.web.enabled = true) :
    let r := realm p
    let profile := Installation.profile r web
    ∃ a b : State, Bootstrapped r empty {} .concurrent a b ∧
      InitialState r empty a.heap b.heap r.globalObject (options {} false false false) ∧
      Conformance.OptionalProperties profile b.heap ∧
      (Conformance.Installation profile {} (stageDispatch r) none empty b.heap ↔
        SourceRejection.Coverage profile) := by
  obtain ⟨a,b,boot,init,_,owner,modules,scripts,checked⟩ := Checks.RealmAudit.installation p
  exact ⟨a,b,boot,init,Installation.optional web owner checked,
    fun ok => SourceRejection.necessary ok.parser (boot.free ⟨b.next⟩ (Nat.le_refl _)),
    fun coverage => Installation.standard web coverage boot owner modules scripts checked⟩

/-- The final HTML comment helper belongs to Annex B even when
the production is used through another extension. -/
theorem excludes_sequence_in_module (rule : Grammar.Rule) (ρ : Grammar.Env)
    (part suffix : Grammar.Stream) :
    ¬ Conformance.allowedUse {moduleGoal := true,annexB := true}
       .SingleLineDelimitedCommentSequence ρ rule part suffix := fun h => Bool.noConfusion (h rfl)

end Checks.Installation
