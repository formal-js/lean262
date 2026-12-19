import Checks.Constructors
import Ecma262.Runtime.ArrayEnds.Public

namespace Checks.ArrayEnds
open Ecma262 Runtime Runtime.ArrayEnds Runtime.ArrayEnds.Boundary
open RealmLayout RealmStages
set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

theorem digits : Number.ToString (Number.ofInt maximum) decimal (lit "4294967295") := by
  obtain ⟨s,ok⟩ := Number.ToString.total (Number.ofInt maximum) decimal
  have eq : s = lit "4294967295" := Subtype.ext ((Index.ofInt_digits maximum
    (by decide) ok).trans (by decide +kernel))
  exact eq ▸ ok

/-- From the actual startup heap, the call throws an error object
after writing the first property above the array-index range. -/
theorem push_maximum (p : Policies) (v : Value) :
    let r := realm p
    ∃ a b : State, Bootstrapped r Checks.RealmLayout.empty {} .concurrent a b ∧
      ∃ final c, Runs (stageDispatch r) b.heap (program r v) final
        (.error (.thrown (.object ⟨b.next+1⟩))) ∧
      final.contexts = b.heap.contexts ∧ final.objects ⟨b.next⟩ = some c ∧
      c.base.own (key "4294967295") = some (DestructuringAudit.Fresh.data v) ∧
      c.base.own lengthKey = some (ArrayInstances.lengthProp maximum true) ∧
      final.objects ⟨b.next+1⟩ = some (errorCell (r.errorProto (.native .rangeError))) := by
  intro r
  obtain ⟨a,b,boot,rest⟩ := Constructors.initialized p
  have ins : Runtime.Flatten.Installed r b.heap := by
    repeat' first | exact rest.1 | obtain ⟨_,rest⟩ := rest
  exact ⟨a,b,boot,public_write ins v (boot.free ⟨b.next⟩ (Nat.le_refl _))
    (boot.free ⟨b.next+1⟩ (Nat.le_succ _)) (by simp) digits⟩

end Checks.ArrayEnds
