module

public import Ecma262.Runtime.PromiseElements.Handlers

@[expose] public section

namespace Ecma262.Runtime.PromiseElements
open ReferenceRecords PromiseAudit ContainerIterators
set_option maxRecDepth 8192
set_option maxHeartbeats 1250000

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {h : Heap} {cap : PromiseCapability} {err o : ObjectId} {v : Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

def rejected (r : Realm) (h : Heap) (err o : ObjectId) (a b : Value) :=
  (pairHeap r (h.set err (blankError r)) o a b).set err (aggregate r o)

/-- A capability is allowed to hold an arbitrary callable. With a
thrower as the rejection function, the AggregateError is still created
and populated before the throw escapes. The observable exception is
the callback's own throw, not that AggregateError. -/
theorem reject_throws {owner : Realm}
    (thrower : Code owner h cap.reject (.promiseClosure (.thunk v true)))
    (free : h.objects err = none) (vacant : h.objects o = none) (ne : err ≠ o)
    (r : Realm) (a b : Value) :
    Runs dispatch h (PromiseCombinators.settle r .any cap [a,b])
      (rejected r h err o a b) (.error (.thrown v)) := by
  let mid := pairHeap r (h.set err (blankError r)) o a b
  have built : ObjectLists.array r [a,b] (h.set err (blankError r)) mid (.ok o) := by
    have arr := TemplateAudit.ecma initial opts host policy
    rw [←ObjectLists.run_array arr,ArrayIteration.pair_iff arr]
    exact ⟨o,(Heap.get_other _ _ _ _ ne.symm).trans vacant,rfl,rfl⟩
  have seen : mid.objects err = some (blankError r) := by
    simp only [mid,pairHeap,Heap.get_other _ _ _ _ ne,Heap.get_set]
  obtain ⟨c,found,fy,ow,callable⟩ := thrower.live
  have p : cap.reject ≠ err := by intro eq; rw [eq,free] at found; cases found
  have q : cap.reject ≠ o := by intro eq; rw [eq,vacant] at found; cases found
  let f := rejected r h err o a b
  have still : f.objects cap.reject = some c := by
    simp only [f,rejected,pairHeap,Heap.get_other _ _ _ _ p,Heap.get_other _ _ _ _ q,found]
  have target : Code owner f cap.reject (.promiseClosure (.thunk v true)) :=
    ⟨_,still,fy,ow,callable⟩
  apply any_iff.mpr
  refine ⟨err,o,mid,free,built,ne,seen,?_⟩
  change Runs dispatch f (call (.object cap.reject) .undefined [.object err]) f (.error (.thrown v))
  rw [target.call_iff,active,GlobalAudit.restored]
  refine ⟨entered owner cap.reject f,?_,rfl⟩
  exact Runs.expose_thrown owner .done

end Ecma262.Runtime.PromiseElements
