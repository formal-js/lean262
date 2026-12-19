import Ecma262.Runtime.ExpressionCoverage.Total.Coverage
import Checks.Installation

namespace Checks.SourceTotal
open Ecma262 Ecma262.Runtime Ecma262.Runtime.RealmLayout Ecma262.Runtime.RealmStages
open Ecma262.Runtime.StandardObjects Checks.RealmLayout

/-- The initialized realm and the parser obligations refer to the same
heap. This includes both browser modes, with their respective optional
properties. No source, storage or initialization hypotheses remain. -/
theorem default_host (p : Policies) (web : p.browser = true → p.web.enabled = true) :
    let r := realm p
    let profile := Installation.profile r web
    ∃ a b : State, Bootstrapped r empty {} .concurrent a b ∧
      InitialState r empty a.heap b.heap r.globalObject (options {} false false false) ∧
      Conformance.Installation profile {} (stageDispatch r) none empty b.heap := by
  obtain ⟨a,b,boot,init,_,both⟩ := Checks.Installation.default_host p web
  exact ⟨a,b,boot,init,both.mpr (Runtime.SourceTotal.coverage _)⟩

end Checks.SourceTotal
