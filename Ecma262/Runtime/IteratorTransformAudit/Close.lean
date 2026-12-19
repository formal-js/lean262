module

public import Ecma262.Runtime.IteratorTransformAudit.FlatMap
public import Ecma262.Runtime.IteratorTransformAudit.Concat

@[expose] public section

namespace Ecma262.Runtime.IteratorTransformAudit
open ReferenceRecords
open IteratorVisitAudit (counter close run_cleanup)
open ArrayFrom (guarded guarded_error)
open DestructuringAudit (cleanup)
open ZipAudit (Prepared Cleanup close_iff)
open ArgumentAudit (stepValue)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {r : Realm} {it inner : IteratorRecord} {fn v reason : Value}
    {i : Nat} {h mid after f : Heap} {err : Abrupt} {x : Value}

theorem guarded_throw {work : Effect α} (thrown : work h mid (.error (.thrown reason)))
    (closed : cleanup δ it mid f answer) :
    guarded δ r it work h f (.error (.thrown reason)) := by
  apply guarded_error.mpr
  refine ⟨_,_,mid,.thrown reason,thrown,⟨rfl,rfl⟩,answer,?_,rfl⟩
  change run _ _ _ _ _
  rw [run_cleanup]; exact closed

theorem guarded_fault {work : Effect α} {o : ObjectId}
    (failed : work h mid (.error (.fault kind))) (free : mid.objects o = none)
    (closed : cleanup δ it (mid.set o (errorCell (r.errorProto (.native kind)))) f answer) :
    guarded δ r it work h f (.error (.thrown (.object o))) := by
  apply guarded_error.mpr
  refine ⟨_,_,_,.thrown (.object o),failed,⟨o,free,rfl,rfl⟩,answer,?_,rfl⟩
  change run _ _ _ _ _
  rw [run_cleanup]; exact closed

/-- The callback's own throw wins over the outcome of return. -/
theorem map_throw
    (got : stepValue δ r it h mid (.ok (some v)))
    (thrown : dispatchCall δ fn .undefined [v,.number (counter i)] mid after
      (.error (.thrown reason))) (closed : cleanup δ it after f answer) :
    Runs δ h (lazyStep r (.map it fn (previous i))) f (.error (.thrown reason)) :=
  map_error.mpr (.inr ⟨_,_,got,guarded_throw thrown closed⟩)

theorem filter_throw
    (got : stepValue δ r it h mid (.ok (some v)))
    (thrown : dispatchCall δ fn .undefined [v,.number (counter i)] mid after
      (.error (.thrown reason))) (closed : cleanup δ it after f answer) :
    Runs δ h (lazyStep r (.filter it fn (previous i))) f (.error (.thrown reason)) :=
  filter_error.mpr ⟨_,_,.nil,.inr ⟨_,_,got,guarded_throw thrown closed⟩⟩

/-- flatMap rejects even a string primitive. The generated TypeError
exists before return is looked up on the outer iterator. -/
theorem flat_primitive {o : ObjectId} {mapped : Value}
    (got : tested δ r it fn i h mid v mapped) (primitive : mapped.kind ≠ .object)
    (free : mid.objects o = none)
    (closed : cleanup δ it (mid.set o (errorCell (r.errorProto (.native .typeError)))) f answer) :
    Runs δ h (lazyStep r (.flatMap it fn (counter i) none)) f (.error (.thrown (.object o))) := by
  have bad : flatten δ r mapped mid mid (.error (.fault .typeError)) := by
    cases mapped <;> first | exact ⟨rfl,rfl⟩ | exact False.elim (primitive rfl)
  exact flat_error.mpr ⟨_,_,.nil,.inr ⟨_,_,_,got,guarded_fault bad free closed⟩⟩

/-- An inner step failure closes only the outer. This is different from
a return received while suspended at an inner yield. -/
theorem flat_inner_throw
    (bad : stepValue δ r inner h mid (.error (.thrown reason)))
    (closed : cleanup δ it mid f answer) :
    Runs δ h (lazyStep r (.flatMap it fn (counter i) (some inner))) f
      (.error (.thrown reason)) :=
  flat_error.mpr ⟨_,_,.nil,guarded_throw bad closed⟩

abbrev Result := Option (ObjectId × HelperState)

/-- With no pending iterator open, a return from concat performs no
user-visible work in the closure. -/
theorem concat_unopened (pending : List LazyIterable) :
    run δ (runHelperClosure r (.lazy (.concat pending none)) true) = success none :=
  run_done none

def single (δ : Dispatch) (r : Realm) (it : IteratorRecord) : Effect Result :=
  fun h f out => ∃ mid result, close δ it (.ok none) h mid result ∧ Prepared r mid result f out

theorem return_single (s : LazyState) (only : s.openIterators = [it]) :
    run δ (runHelperClosure r (.lazy s) true) = single δ r it := by
  change run δ (iteratorCloseAll r s.openIterators (.ok none : Outcome Result)) = _
  rw [only]
  funext h f out
  apply propext
  rw [run,close_iff]
  constructor
  · rintro ⟨_,trace⟩
    cases trace with
    | cons start head tail =>
      obtain ⟨rfl,rfl⟩ := start
      cases tail with
      | nil endStep =>
        change run _ _ _ _ _ at head
        rw [run_cleanup] at head
        exact ⟨_,_,⟨_,head,rfl⟩,endStep⟩
  · rintro ⟨_,_,⟨_,head,rfl⟩,endStep⟩
    rw [← run_cleanup (r := r)] at head
    exact ⟨_,.cons ⟨rfl,rfl⟩ head (.nil endStep)⟩

theorem return_concat (pending : List LazyIterable) :
    run δ (runHelperClosure r (.lazy (.concat pending (some it))) true) = single δ r it :=
  return_single _ rfl

theorem return_map (prev : Option Number) :
    run δ (runHelperClosure r (.lazy (.map it fn prev)) true) = single δ r it :=
  return_single _ rfl

theorem return_filter (prev : Option Number) :
    run δ (runHelperClosure r (.lazy (.filter it fn prev)) true) = single δ r it :=
  return_single _ rfl

/-- The inner gets the return first. Any fault from it is materialized
before the outer cleanup, and its throw survives the outer's reply. -/
theorem return_flat {out : Outcome Result} (k : Number) :
    Runs δ h (runHelperClosure r (.lazy (.flatMap it fn k (some inner))) true) f out ↔
      ∃ mid p prepared q last result, close δ inner (.ok none) h mid p ∧
        Prepared r mid p prepared q ∧ close δ it q prepared last result ∧
        Prepared r last result f out := by
  change Runs δ h (iteratorCloseAll r [it,inner] (.ok none)) f out ↔ _
  rw [close_iff]
  constructor
  · rintro ⟨_,trace⟩
    cases trace with
    | cons start head tail =>
      obtain ⟨rfl,rfl⟩ := start
      cases tail with
      | cons prep second rest =>
        cases rest with
        | nil endStep =>
          change run _ _ _ _ _ at head second
          rw [run_cleanup] at head second
          exact ⟨_,_,_,_,_,_,⟨_,head,rfl⟩,prep,⟨_,second,rfl⟩,endStep⟩
  · rintro ⟨_,_,_,_,_,_,⟨_,head,rfl⟩,prep,⟨_,second,rfl⟩,endStep⟩
    rw [← run_cleanup (r := r)] at head second
    exact ⟨_,.cons ⟨rfl,rfl⟩ head (.cons prep second (.nil endStep))⟩

theorem return_flat_throw (k : Number)
    (bad : cleanup δ inner h mid (.error (.thrown reason)))
    (closed : cleanup δ it mid f answer) :
    Runs δ h (runHelperClosure r (.lazy (.flatMap it fn k (some inner))) true) f
      (.error (.thrown reason)) :=
  (return_flat k).mpr ⟨mid,.error (.thrown reason),mid,.error (.thrown reason),f,
    .error (.thrown reason),⟨_,bad,rfl⟩,⟨rfl,rfl⟩,⟨_,closed,rfl⟩,⟨rfl,rfl⟩⟩

end Ecma262.Runtime.IteratorTransformAudit
