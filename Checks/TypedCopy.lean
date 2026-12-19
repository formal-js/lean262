import Checks.Constructors
import Ecma262.Runtime.TypedCopy.Fixture
import Ecma262.Runtime.TypedCopy.Window

namespace Checks.TypedCopy
open Ecma262 Runtime RealmLayout RealmStages
open Runtime.TypedCopy Runtime.TypedCopy.Overlap
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 2200

/-- The overlapping slice uses the installed TypedArray.prototype.slice
and Object constructor. All earlier objects remain exactly as they were.
For [1,2,3,4] the resulting four bytes are [1,1,1,1]. -/
theorem overwrite (p : Policies) (x : Fin 256) (xs : Memory.Bytes) (small : xs.length+1 < 2^53) :
    let r := realm p
    ∃ a b : State, Bootstrapped r Checks.RealmLayout.empty {} .concurrent a b ∧
      ∃ final, Runs (stageDispatch r) b.heap (exampleCall r x xs) final (.ok (.object ⟨b.next+1⟩)) ∧
        final.contexts = b.heap.contexts ∧
        final.objects ⟨b.next⟩ = some (finalBuffer r x xs.length) ∧
        final.objects ⟨b.next+1⟩ = some (target r ⟨b.next⟩ xs.length) ∧ Preserved b.heap final := by
  intro r
  obtain ⟨a,b,boot,_,_,fund,rest⟩ := Constructors.initialized p
  have arr : Runtime.Flatten.Installed r b.heap := by
    repeat' first | exact rest.1 | obtain ⟨_,rest⟩ := rest
  have typed : TypedConstructors.Abstract r b.heap := by
    repeat' first | exact rest.1 | obtain ⟨_,rest⟩ := rest
  exact ⟨a,b,boot,example_run (fund .object) arr typed (fun _ ok => boot.free _ ok) x xs small⟩

end Checks.TypedCopy
