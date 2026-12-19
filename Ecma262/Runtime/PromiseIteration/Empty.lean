module

public import Ecma262.Runtime.PromiseIteration.Intrinsic
public import Ecma262.Runtime.ArrayFrom.Closing
public import Ecma262.Runtime.PromiseElements.Products

@[expose] public section

namespace Ecma262.Runtime.PromiseIteration.Intrinsic
open ReferenceRecords
open PromiseAudit (Installed store stored)
open PromiseAudit.States (capAt Available Spent Pair Extends vacant)
open RealmStages (Clear)
open ArrayFrom.Closing (Identity identity_effect record)
open ArgumentAudit (sync syncMethod iteratorFrom completed stepValue nextObject)
open DestructuringAudit.Fresh (data)
open ReflectAudit (plain)
open StandardConstructors.Generic (readOwn)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 2200

variable {r : Realm} {h f : Heap} {o fn : ObjectId} {i k j : Nat}

def emptyIterator (r : Realm) (fn : ObjectId) : Cell :=
  let a := (Ordinary.create none).put (.sym r.iteratorSymbol) (data (.object fn))
  let b := a.put (key "next") (data (.object fn))
  plain (b.put (key "done") (data (.boolean true)))

structure Empty (r : Realm) (h : Heap) (o fn : ObjectId) : Prop where
  identity : Identity r h fn
  live : h.objects o = some (emptyIterator r fn)

theorem Empty.extendsHeap (e : Empty r h o fn) (keep : Extends h f) : Empty r f o fn := by
  obtain ⟨c,found,other⟩ := e.identity.live
  exact ⟨⟨c,keep.1 _ _ found,other⟩,keep.1 _ _ e.live⟩

theorem Empty.obtain (e : Empty r h o fn) :
    sync (ecmaDispatch r) r (.object o) h h (.ok (record o fn true)) := by
  have read : Runs (ecmaDispatch r) h (get o (.sym r.iteratorSymbol)) h (.ok (.object fn)) :=
    readOwn (w := true) (e := true) (config := true) e.live rfl rfl (by
      simp [emptyIterator,plain,Ordinary.put,key,data])
  have next : Runs (ecmaDispatch r) h (get o (key "next")) h (.ok (.object fn)) :=
    readOwn (w := true) (e := true) (config := true) e.live rfl rfl rfl
  obtain ⟨c,found,_,_,yes,_⟩ := e.identity.live
  have method : syncMethod (ecmaDispatch r) r (.object o) h h (.ok (some fn)) := by
    refine .inl ⟨_,o,⟨rfl,rfl⟩,.inl
      ⟨_,.object fn,Conventions.method_iff.mp read,.inl ⟨_,c,⟨_,found,rfl,rfl⟩,?_⟩⟩⟩
    simp only [yes,ite_true]
    exact ⟨rfl,rfl⟩
  have iterator : iteratorFrom (ecmaDispatch r) (.object o) fn h h (.ok (record o fn true)) :=
    .inl ⟨_,_,identity_effect e.identity o,.inl ⟨_,o,⟨rfl,rfl⟩,.inl
      ⟨_,_,Conventions.method_iff.mp next,rfl,rfl⟩⟩⟩
  exact .inl ⟨_,some fn,method,iterator⟩

theorem Empty.done (e : Empty r h o fn) :
    stepValue (ecmaDispatch r) r (record o fn true) h h (.ok none) := by
  have done : Runs (ecmaDispatch r) h (get o (key "done")) h (.ok (.boolean true)) :=
    readOwn (w := true) (e := true) (config := true) e.live rfl rfl rfl
  have step : nextObject (ecmaDispatch r) (record o fn true) none h h (.ok o) :=
    .inl ⟨_,_,identity_effect e.identity o,rfl,rfl⟩
  have complete : ArgumentAudit.completed (ecmaDispatch r) r o h h (.ok true) :=
    .inl ⟨_,.boolean true,Conventions.method_iff.mp done,rfl,rfl⟩
  exact .inl ⟨_,none,.inl ⟨_,_,step,.inl ⟨_,true,complete,rfl,rfl⟩⟩,rfl,rfl⟩

/-- The empty race performs both iterator calls and the done read, and
leaves the fresh promise pending. No result record was allocated, no
resolver was consumed, and no job or rejection event was appended. -/
theorem empty_race (ins : Installed r h i) (clear : Clear ⟨h,k⟩) (free : vacant h j)
    (e : Empty r h o fn) :
    let last := {after r .race h i k j with contexts := h.contexts}
    Runs (ecmaDispatch r) h (publicCall r .race (.object r.promiseConstructor) [.object o]) last
        (.ok (.object ⟨k+1⟩)) ∧
      last.objects ⟨k+1⟩ = some (PromiseAudit.initial r.promiseProto) ∧
      Available last ⟨j+1⟩ ⟨k+1⟩ ∧ vacant last (j+2) ∧
      last.rejectionEvents = h.rejectionEvents ∧ last.promiseJobs = h.promiseJobs := by
  obtain ⟨_,ready⟩ := prepared (caller := r) (opts := {}) ins clear free .race
  have submit := fun f => through_iterator (caller := r) (opts := {}) (f := f)
    ins clear free .race (.object o)
  generalize eq : after r .race h i k j = made at ready submit ⊢
  intro last
  refine ⟨?_,ready.pending,ready.available,ready.records,ready.events,ready.jobs⟩
  apply submit made
  intro _ ready
  have fresh := e.extendsHeap ready.kept
  exact .inr ⟨_,_,_,_,fresh.obtain,⟨_,rfl,.done fresh.done ⟨rfl,rfl⟩⟩,rfl,rfl⟩

end Ecma262.Runtime.PromiseIteration.Intrinsic
