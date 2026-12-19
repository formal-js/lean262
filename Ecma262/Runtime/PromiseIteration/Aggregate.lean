module

public import Ecma262.Runtime.PromiseIteration.Empty

@[expose] public section

namespace Ecma262.Runtime.PromiseIteration.Intrinsic
open ReferenceRecords
open PromiseAudit (Installed store stored)
open PromiseAudit.States (capAt Spent Extends vacant)
open PromiseElements (aggregate blankError)
open RealmStages (Clear)
open ArrayFrom.Closing (record)

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 2200

variable {r : Realm} {h f : Heap} {o fn : ObjectId} {i k j : Nat}

def decremented (f : Heap) (j : Nat) :=
  store (store f ⟨j+2⟩ (.results [] 1)) ⟨j+2⟩ (.results [] 0)

def withAggregate (r : Realm) (f : Heap) (k j : Nat) :=
  let a := (decremented f j).set ⟨k+4⟩ (blankError r)
  let b := a.set ⟨k+5⟩ (ArrayInstances.initial r 0)
  b.set ⟨k+4⟩ (aggregate r ⟨k+5⟩)

def rejectedAny (r : Realm) (f : Heap) (k j : Nat) :=
  PromiseAudit.States.delivered r (withAggregate r f k j)
    ⟨k+1⟩ ⟨j+1⟩ true (.object ⟨k+4⟩)

structure EmptyAny (r : Realm) (h last : Heap) (k j : Nat) : Prop where
  state : last.objects ⟨k+1⟩ = some (PromiseAudit.States.plain r (.rejected (.object ⟨k+4⟩)))
  error : last.objects ⟨k+4⟩ = some (aggregate r ⟨k+5⟩)
  errors : last.objects ⟨k+5⟩ = some (ArrayInstances.initial r 0)
  consumed : Spent last ⟨j+1⟩
  count : last.promiseRecords ⟨j+2⟩ = some (.results [] 0)
  events : last.rejectionEvents = h.rejectionEvents ++ [(⟨k+1⟩,false)]
  jobs : last.promiseJobs = h.promiseJobs

theorem any_result (ready : Ready r h f i k j) :
    EmptyAny r h (rejectedAny r f k j) k j := by
  obtain ⟨live,spent,kept,records,jobs,_⟩ := PromiseAudit.States.delivered_at r
    (withAggregate r f k j) ⟨k+1⟩ ⟨j+1⟩ true (.object ⟨k+4⟩)
  refine ⟨live,?_,?_,spent,?_,?_,jobs.trans ready.jobs⟩
  · exact (kept _ (by simp)).trans (Heap.get_set ..)
  · exact (kept _ (by simp)).trans ((Heap.get_other _ _ _ _ (by simp)).trans (Heap.get_set ..))
  · exact (records _ (by simp)).trans (stored ..)
  · exact congrArg (fun events => events ++ [(⟨k+1⟩,false)]) ready.events

theorem any_decrement (ready : Ready r h f i k j) :
    endCount (ecmaDispatch r) r .any (capAt k) ⟨j+2⟩
      (store f ⟨j+2⟩ (.results [] 1)) (rejectedAny r f k j) (.ok (.object ⟨k+1⟩)) := by
  let counted := store f ⟨j+2⟩ (.results [] 1)
  let start := decremented f j
  let a := start.set ⟨k+4⟩ (blankError r)
  let b := a.set ⟨k+5⟩ (ArrayInstances.initial r 0)
  let published := withAggregate r f k j
  have room : start.objects ⟨k+4⟩ = none := ready.objects _ (Nat.le_refl _)
  have more : a.objects ⟨k+5⟩ = none :=
    (Heap.get_other _ _ _ _ (by simp)).trans (ready.objects _ (by simp))
  have pair : (⟨j+1⟩ : RecordId) ≠ ⟨j+2⟩ := by simp
  have active : PromiseAudit.States.Available published ⟨j+1⟩ ⟨k+1⟩ := by
    change start.promiseRecords ⟨j+1⟩ = _
    simp only [start,decremented,store,ite_eq_right pair]; exact ready.available
  have kept {x : ObjectId} (lt : x.id < k+4) : published.objects x = f.objects x := by
    have p : x ≠ ⟨k+4⟩ := by intro eq; subst x; exact Nat.lt_irrefl _ lt
    have q : x ≠ ⟨k+5⟩ := by intro eq; subst x; simp at lt
    simp only [published,withAggregate,Heap.get_other _ _ _ _ p,Heap.get_other _ _ _ _ q]; rfl
  have promise : published.objects ⟨k+1⟩ = some (PromiseAudit.initial r.promiseProto) :=
    (kept (by simp)).trans ready.pending
  have code : PromiseAudit.Code r published ⟨k+3⟩ (.promiseClosure (.resolve ⟨j+1⟩ true)) := by
    obtain ⟨_,live,fields⟩ := ready.functions.reject.live
    exact ⟨_,(kept (by simp)).trans live,fields⟩
  have emit : Runs (ecmaDispatch r) start (PromiseCombinators.settle r .any (capAt k) [])
      (rejectedAny r f k j) (.ok .undefined) := by
    apply PromiseElements.any_iff.mpr
    exact ⟨⟨k+4⟩,⟨k+5⟩,b,room,⟨_,more,rfl,rfl⟩,by simp,
      (Heap.get_other _ _ _ _ (by simp)).trans (Heap.get_set ..),
      PromiseAudit.States.send code promise active (fun e => by cases e)⟩
  change run (ecmaDispatch r) _ _ _ _ at emit
  rw [PromiseElements.run_settle (TemplateAudit.ecma _ _ _ _)] at emit
  have count : counted.promiseRecords ⟨j+2⟩ = some (.results [] 1) := stored ..
  have dec : PromiseElements.decrement (ecmaDispatch r) r .any (capAt k) ⟨j+2⟩ none
      counted (rejectedAny r f k j) (.ok .undefined) :=
    .inl ⟨_,.results [] 1,⟨_,count,rfl,rfl⟩,.inl ⟨_,[],⟨rfl,rfl⟩,
      .inl ⟨start,(),⟨_,count,rfl,rfl⟩,emit⟩⟩⟩
  exact .inl ⟨_,_,dec,rfl,rfl⟩

theorem any_body (ready : Ready r h f i k j) (e : Empty r f o fn) :
    perform (ecmaDispatch r) r .any (record o fn true) r.promiseConstructor
      (capAt k) ⟨i+5⟩ f (rejectedAny r f k j)
      (.ok ((record o fn true).finish,.ok (.object ⟨k+1⟩))) := by
  have room : f.promiseRecords ⟨j+2⟩ = none := ready.records _ (Nat.le_refl _)
  have same := e.extendsHeap (Extends.store room (.results [] 1))
  exact counted_iff.mpr ⟨⟨j+2⟩,_,room,rfl,.done same.done (any_decrement ready)⟩

end Ecma262.Runtime.PromiseIteration.Intrinsic
