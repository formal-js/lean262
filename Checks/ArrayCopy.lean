import Checks.Constructors
import Ecma262.Runtime.ArrayCopy.Boundary

namespace Checks.ArrayCopy
open Ecma262 Runtime Runtime.ArrayCopy.Boundary
open RealmLayout RealmStages
set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

theorem concat_maximum_twice (p : Policies) :
    let r := realm p
    ∃ a b : State, Bootstrapped r Checks.RealmLayout.empty {} .concurrent a b ∧
      ∃ final, Runs (stageDispatch r) b.heap (program r) final
        (.error (.thrown (.object ⟨b.next+2⟩))) ∧
      final.contexts = b.heap.contexts ∧ final.objects ⟨b.next⟩ = some ArrayEnds.Boundary.full ∧
      final.objects ⟨b.next+1⟩ = some (ArrayInstances.initial r 0) ∧
      final.objects ⟨b.next+2⟩ = some (errorCell (r.errorProto (.native .rangeError))) := by
  intro r
  obtain ⟨a,b,boot,rest⟩ := Constructors.initialized p
  have ins : Runtime.Flatten.Installed r b.heap := by
    repeat' first | exact rest.1 | obtain ⟨_,rest⟩ := rest
  exact ⟨a,b,boot,public_twice ins (boot.free ⟨b.next⟩ (Nat.le_refl _))
    (boot.free ⟨b.next+1⟩ (Nat.le_succ _)) (boot.free ⟨b.next+2⟩ (Nat.le_add_right _ _))
    (by simp) (by simp) (by simp)⟩

end Checks.ArrayCopy
