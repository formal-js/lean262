module

public import Ecma262.Runtime.PromiseIteration.Public
public import Ecma262.Runtime.ArrayFrom.Closing

@[expose] public section

namespace Ecma262.Runtime.PromiseIteration.Closing
open ReferenceRecords
open ArrayFrom.Closing (Identity self record afterError yielded cleanup)
open ReflectAudit (plain)
open ReflectAudit.Order (Pop mark)
open StandardConstructors.Generic (readOwn)
open DestructuringAudit.Fresh (data)
open WeakConstructors (Entry enter)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {r : Realm} {h f : Heap} {o identity pop err promise ctor yes : ObjectId}

/-- Pop, used as an abrupt user-supplied rejecting function, receives
undefined and so throws on ToObject before reading any other property. -/
theorem reject_throws (entry : Pop r h pop) (free : h.objects err = none) (v : Value) :
    dispatchCall (ecmaDispatch r) (.object pop) .undefined [v] h (afterError r h err)
      (.error (.thrown (.object err))) := by
  rw [← run_call]
  apply (Entry.call_iff entry).mpr
  have act : Runs (ecmaDispatch r) (enter h r pop) (ArrayFn.pop r .undefined)
      (enter h r pop) (.error (.fault .typeError)) := .done
  exact withContext_restores _ h _ _ _ _ (act.expose_fault r (o := err) free)

/-- A user-supplied resolve can return the receiver. A noncallable then
on that object faults inside the subscription, after one yield. -/
theorem failed_visit (id : Identity r h identity)
    (found : h.objects o = some (plain (self r identity pop true)))
    (ctorLive : h.objects ctor = some (plain ((Ordinary.create none).put (key "then")
      (data .undefined)))) (cap : PromiseCapability) :
    perform (ecmaDispatch r) r .race (record o identity true) ctor cap identity h h
      (.ok (record o identity true,.error (.fault .typeError))) := by
  have read : Runs (ecmaDispatch r) h (get ctor (key "then")) h (.ok .undefined) :=
    readOwn (w := true) (e := true) (config := true) ctorLive rfl rfl rfl
  have answer : dispatchCall (ecmaDispatch r) (.object identity) (.object ctor) [.null]
      h h (.ok (.object ctor)) := by
    rw [← run_call]
    apply id.call_iff.mpr
    have inside : Runs (ecmaDispatch r) (enter h r identity) (.done (Value.object ctor))
        (enter h r identity) (.ok (.object ctor)) := .done
    exact withContext_restores _ h (enter h r identity) _ _ _ (inside.expose_normal r)
  exact ⟨_,rfl,.abrupt (yielded id found) (race_failed.mpr (.inr
    ⟨_,_,answer,.inl ⟨_,ctor,⟨rfl,rfl⟩,.inl ⟨_,.undefined,Conventions.method_iff.mp read,rfl,rfl⟩⟩⟩))⟩

/-- Using pop as return adds the length marker. Using pop as the
capability's reject throws a second distinct TypeError. The original
allocated error and the cleanup effects are both retained. -/
theorem two_errors (entry : Pop r h pop)
    (found : h.objects o = some (plain (self r identity pop true)))
    (room : h.objects err = none) (free : h.objects later = none) (distinct : later ≠ err)
    (promise yes : ObjectId) :
    let closed := (afterError r h err).set o (mark (self r identity pop true))
    let last := afterError r closed later
    Runs (ecmaDispatch r) h (finishPromiseCombination r ⟨promise,yes,pop⟩
      (record o identity true,.error (.fault .typeError))) last (.error (.thrown (.object later))) ∧
      last.objects err = some (errorCell (r.errorProto (.native .typeError))) ∧
      last.objects later = some (errorCell (r.errorProto (.native .typeError))) ∧
      StandardObjects.own last o lengthKey = some (data (.number .zero)) := by
  intro closed last
  have sep : o ≠ err := by rintro rfl; rw [found] at room; contradiction
  have other : o ≠ later := by rintro rfl; rw [found] at free; contradiction
  have p : Pop r (afterError r h err) pop := Entry.after entry
    (Heap.get_other _ _ _ _ (Entry.fresh_ne entry room))
  have live := (Heap.get_other h err o (errorCell (r.errorProto (.native .typeError))) sep).trans found
  have diff : pop ≠ o := by
    obtain ⟨_,atPop,_,tag,_⟩ := entry.live
    intro same; subst pop; rw [found] at atPop; cases atPop; cases tag
  have p' : Pop r closed pop := Entry.after p (Heap.get_other _ _ _ _ diff)
  have next : closed.objects later = none :=
    (Heap.get_other _ _ _ _ other.symm).trans ((Heap.get_other _ _ _ _ distinct).trans free)
  refine ⟨?_,(Heap.get_other _ _ _ _ distinct.symm).trans
    ((Heap.get_other _ _ _ _ sep.symm).trans (Heap.get_set ..)),Heap.get_set ..,?_⟩
  · change run _ _ _ _ _
    rw [run_finish]
    exact (on_fault rfl).mpr ⟨err,closed,_,room,cleanup p live,
      deliver_iff.mpr (.inr ⟨_,reject_throws p' next (.object err),rfl⟩)⟩
  · simp only [last,afterError,StandardObjects.own,Heap.get_other _ _ _ _ other,
      closed,Heap.get_set,Option.bind_some]; rfl

end Ecma262.Runtime.PromiseIteration.Closing
