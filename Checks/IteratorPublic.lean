import Checks.Constructors
import Ecma262.Runtime.IteratorPublic.Zip

namespace Checks.IteratorPublic
open Ecma262 Runtime RealmLayout RealmStages
open Runtime.RealmAudit Checks.RealmLayout Checks.RealmAudit
open Runtime.IteratorConstructors Runtime.IteratorPublic ReferenceRecords
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- All members are accessible in one and the same initialized realm.
The arbitrary call target covers direct reads, borrowed methods and
inherited reads on ordinary unshadowed chains. -/
theorem initialized (p : Policies) :
    let r := realm p
    ∃ a b : State, Bootstrapped r empty {} .concurrent a b ∧
      Installed r b.heap ∧
      (∀ m ∈ catalog r, ∃ fn, Linked r b.heap m fn ∧
        ∀ o, Path b.heap m.prop (m.site.target r) o →
          ∀ recv args f out, Runs dispatch b.heap (publicCall o m.prop recv args) f out ↔
            ArrayPublic.observe r fn (run dispatch (m.code.program r recv args)) b.heap f out) ∧
      (∀ keyed, ∃ fn, Linked r b.heap (zipMethod keyed) fn ∧ ∀ recv args f out,
        Runs dispatch b.heap (publicCall r.iteratorConstructor (zipMethod keyed).prop recv args) f out ↔
          ArrayPublic.observe r fn (zipped dispatch r keyed args) b.heap f out) := by
  intro r
  obtain ⟨a,b,boot,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ins,_⟩ := Constructors.initialized p
  refine ⟨a,b,boot,ins,?_,zip_public ins⟩
  intro m member
  obtain ⟨fn,link⟩ := ins.methods m member
  exact ⟨fn,link,fun _ path _ _ _ _ => observed ins link path rfl⟩

end Checks.IteratorPublic
