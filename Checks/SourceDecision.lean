import Ecma262.Runtime.SourceDecision
import Checks.Installation

namespace Checks.SourceDecision
open Ecma262 Ecma262.Runtime Ecma262.Runtime.SourceDecision Ecma262.Grammar
open Grammar.SourceCode Grammar.Chart.Total

/-- Agreement and successful translation have to hold for every
source, including sources for which neither predicate classifies the
domain of a specification operation. The decision here checks each
source individually. -/
theorem installation (p : Runtime.RealmLayout.Policies) (web : p.browser = true → p.web.enabled = true)
    (budget : Nat) :
    let r := Runtime.RealmLayout.realm p
    let profile := Runtime.Installation.profile r web
    ∃ a b : RealmStages.State,
      RealmStages.Bootstrapped r Checks.RealmLayout.empty {} .concurrent a b ∧
      (Conformance.Installation profile {} (RealmStages.stageDispatch r) none Checks.RealmLayout.empty b.heap ↔
       ∀ src, @decide _ (decideBoth profile src budget) = true) := by
  obtain ⟨a,b,boot,_,_,install⟩ := Checks.Installation.default_host p web
  refine ⟨a,b,boot,install.trans ((coverage_iff _).trans ?_)⟩
  exact forall_congr' fun src => (@decide_eq_true_iff _ (decideBoth _ src budget)).symm

def acceptsSource (entry : Entry) (f : Features) (src : Source) (n : Nat) : Bool :=
  match totalAccepted entry f src n with
  | .yes .. => true
  | .no .. => false

theorem acceptance (entry : Entry) (f : Features) (src : Source) (n : Nat) :
    acceptsSource entry f src n = true ↔ ∃ tree, Accepted entry f src tree := by
  unfold acceptsSource
  cases totalAccepted entry f src n with
  | yes tree ok => exact ⟨fun _ => ⟨tree,ok⟩,fun _ => rfl⟩
  | no no => exact ⟨by simp,fun ⟨t,ok⟩ => False.elim (no t ok)⟩

theorem independent (entry : Entry) (f : Features) (src : Source) (n m : Nat) :
    acceptsSource entry f src n = acceptsSource entry f src m := by
  rw [Bool.eq_iff_iff,acceptance,acceptance]

private def trial (s : String) (entry := Entry.script) (n := 200000) :=
  acceptsSource entry {} (s.toList.map (fun c => ⟨c.val.toNat, by have := c.valid; omega⟩)) n

#guard trial "a" .script 0
#guard !(trial "()" .script 0)
#guard trial "((a)=>a);"
#guard !(trial "var a;let a;")
#guard !(trial "return 0;")
#guard !(trial "/(/;")
#guard trial "/[a]/u;"
#guard !(trial "export{}")
#guard trial "export{}" .module

end Checks.SourceDecision
