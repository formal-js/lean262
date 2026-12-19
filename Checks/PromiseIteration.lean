import Ecma262.Runtime.PromiseIteration
import Ecma262.Runtime.PromiseAudit.Frame
import Checks.RealmLayout

namespace Checks.PromiseIteration
open Ecma262 Ecma262.Runtime Ecma262.Runtime.PromiseIteration
open RealmLayout RealmStages PromiseAudit
open PromiseAudit.States (Extends vacant Available)
open Checks.RealmLayout (empty)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2200

/-- Run the actual installation from an empty heap, then pick any one
of the four static functions. Null fails in GetIterator and returns a
fresh rejected promise, without a direct throw or queued reactions. -/
theorem null_input (p : Policies) (base : Nat) (kind : Combinator) :
    let r := realm p base
    ∃ (t : State) (f : Heap), Runs (stageDispatch r) empty (installPromise r) t.heap (.ok ()) ∧
      Runs (ecmaDispatch r) t.heap (publicCall r kind (.object r.promiseConstructor) [.null]) f
        (.ok (.object ⟨t.next+1⟩)) ∧
      f.objects ⟨t.next+1⟩ = some (States.plain r (.rejected (.object ⟨t.next+4⟩))) ∧
      f.objects ⟨t.next+4⟩ = some (errorCell (r.errorProto (.native .typeError))) ∧
      f.rejectionEvents = t.heap.rejectionEvents ++ [(⟨t.next+1⟩,false)] ∧
      f.promiseJobs = t.heap.promiseJobs := by
  intro r
  have fresh : Clear ⟨empty,base+129⟩ := fun _ _ => rfl
  obtain ⟨t,pass,_,ran,ins⟩ := install_layout p base (Nat.le_refl _) rfl rfl fresh
  have clear := checkAll_clear _ _ _ _ fresh pass
  have free : vacant t.heap 0 := by intro id _; rw [frame pass]; rfl
  obtain ⟨call,state,error,_,event,jobs,_⟩ :=
    PromiseIteration.Intrinsic.rejected (caller := r) (opts := {}) ins clear free kind
  exact ⟨t,_,ran,call,state,error,event,jobs⟩

private theorem fixture {r : Realm} {h : Heap} {i k j : Nat} (ins : Installed r h i)
    (clear : Clear ⟨h,k⟩) (free : vacant h j) :
    ∃ g, Installed r g i ∧ Clear ⟨g,k+2⟩ ∧ vacant g j ∧
      PromiseIteration.Intrinsic.Empty r g ⟨k+1⟩ ⟨k⟩ := by
  let name := lit "[Symbol.iterator]"
  let identity := StandardObjects.builtFunction r .iteratorIdentity r.functionProto 0 name name
  let a := h.set ⟨k⟩ identity
  let b := a.set ⟨k+1⟩ (PromiseIteration.Intrinsic.emptyIterator r ⟨k⟩)
  have add : Extends h a := Extends.add (clear _ (Nat.le_refl _)) _
  have more : Extends a b := Extends.add
    ((Heap.get_other _ _ _ _ (by simp)).trans (clear _ (by simp))) _
  have space : Clear ⟨b,k+2⟩ := by
    intro obj ge
    change k+2 ≤ obj.id at ge
    have ne : obj ≠ ⟨k⟩ := by intro eq; subst obj; simp at ge; omega
    have diff : obj ≠ ⟨k+1⟩ := by intro eq; subst obj; simp at ge
    exact (Heap.get_other _ _ _ _ diff).trans
      ((Heap.get_other _ _ _ _ ne).trans (clear _ (by change k ≤ obj.id; omega)))
  exact ⟨b,(add.trans more).installed ins,space,free,
    ⟨⟨identity,more.1 _ _ (Heap.get_set ..),rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,Heap.get_set ..⟩⟩

/-- On two independent runs of the same actual empty iterator fixture,
race never triggers either resolving function, while any rejects with
an AggregateError whose errors array is empty. -/
theorem empty_inputs (p : Policies) (base : Nat) :
    let r := realm p base
    ∃ (g : Heap) (k : Nat) (a b : Heap),
      Runs (ecmaDispatch r) g (publicCall r .race (.object r.promiseConstructor)
        [.object ⟨k+1⟩]) a (.ok (.object ⟨k+2+1⟩)) ∧
      a.objects ⟨k+2+1⟩ = some (initial r.promiseProto) ∧
      Available a ⟨0+1⟩ ⟨k+2+1⟩ ∧ a.promiseJobs = g.promiseJobs ∧
      Runs (ecmaDispatch r) g (publicCall r .any (.object r.promiseConstructor)
        [.object ⟨k+1⟩]) b (.ok (.object ⟨k+2+1⟩)) ∧
      PromiseIteration.Intrinsic.EmptyAny r g b (k+2) 0 := by
  intro r
  have fresh : Clear ⟨empty,base+129⟩ := fun _ _ => rfl
  obtain ⟨t,pass,_,_,ins⟩ := install_layout p base (Nat.le_refl _) rfl rfl fresh
  have clear := checkAll_clear _ _ _ _ fresh pass
  have free : vacant t.heap 0 := by intro id _; rw [frame pass]; rfl
  obtain ⟨g,live,room,space,e⟩ := fixture ins clear free
  obtain ⟨race,pending,available,_,_,jobs⟩ :=
    PromiseIteration.Intrinsic.empty_race live room space e
  obtain ⟨b,any,result,_⟩ := PromiseIteration.Intrinsic.empty_any live room space e
  exact ⟨g,t.next,_,b,race,pending,available,jobs,any,result⟩


open ArrayFrom.Closing (Identity record self afterError)
open ReflectAudit (plain)
open ReflectAudit.Order (Pop mark)
open DestructuringAudit.Fresh (data)

/-- The cached resolve returns its receiver, whose then is not callable.
The same pop function mutates the iterator during return and throws
when used with undefined as the rejecting receiver. Both TypeErrors
survive, but only the second propagates. -/
theorem subscription_fault {r : Realm} {h : Heap} {o identity pop ctor err later : ObjectId}
    (id : Identity r h identity) (entry : Pop r h pop)
    (found : h.objects o = some (plain (self r identity pop true)))
    (ctorLive : h.objects ctor = some (plain ((Ordinary.create none).put (key "then")
      (data .undefined))))
    (room : h.objects err = none) (free : h.objects later = none) (distinct : later ≠ err)
    (promise yes : ObjectId) :
    let closed := (afterError r h err).set o (mark (self r identity pop true))
    let last := afterError r closed later
    let cap : PromiseCapability := ⟨promise,yes,pop⟩
    Runs (ecmaDispatch r) h (do
        let reply ← performPromiseRace r (record o identity true) ctor cap identity
        finishPromiseCombination r cap reply) last (.error (.thrown (.object later))) ∧
      last.objects err = some (errorCell (r.errorProto (.native .typeError))) ∧
      last.objects later = some (errorCell (r.errorProto (.native .typeError))) ∧
      StandardObjects.own last o lengthKey = some (data (.number .zero)) := by
  intro _ _ cap
  obtain ⟨closing,objects⟩ := Closing.two_errors entry found room free distinct promise yes
  have visit := Closing.failed_visit id found ctorLive cap
  rw [← run_perform (TemplateAudit.ecma _ _ _ _)] at visit
  exact ⟨Runs.bind_normal visit closing,objects⟩

end Checks.PromiseIteration
