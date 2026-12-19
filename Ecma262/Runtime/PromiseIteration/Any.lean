module

public import Ecma262.Runtime.PromiseIteration.Aggregate

@[expose] public section

namespace Ecma262.Runtime.PromiseIteration.Intrinsic
open PromiseAudit (Installed)
open PromiseAudit.States (vacant)
open RealmStages (Clear)

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 2200

variable {r : Realm} {h : Heap} {o fn : ObjectId} {i k j : Nat}

/-- Empty any runs the installed method, builds the actual AggregateError
and empty array, and calls the intrinsic Reject during the final
decrement. The promise stores that very object as its rejection reason. -/
theorem empty_any (ins : Installed r h i) (clear : Clear ⟨h,k⟩) (free : vacant h j)
    (e : Empty r h o fn) :
    ∃ last, Runs (ecmaDispatch r) h (publicCall r .any (.object r.promiseConstructor) [.object o])
        last (.ok (.object ⟨k+1⟩)) ∧ EmptyAny r h last k j ∧ last.contexts = h.contexts := by
  obtain ⟨_,ready⟩ := prepared (caller := r) (opts := {}) ins clear free .any
  have submit := fun f => through_iterator (caller := r) (opts := {}) (f := f)
    ins clear free .any (.object o)
  generalize eq : after r .any h i k j = made at ready submit
  let last := rejectedAny r made k j
  obtain ⟨s,err,errors,spent,count,events,jobs⟩ := any_result ready
  refine ⟨{last with contexts := h.contexts},?_,⟨s,err,errors,spent,count,events,jobs⟩,rfl⟩
  apply submit last
  intro _ ready
  have iterator := e.extendsHeap ready.kept
  exact .inr ⟨_,_,_,_,iterator.obtain,any_body ready iterator,rfl,rfl⟩

end Ecma262.Runtime.PromiseIteration.Intrinsic
