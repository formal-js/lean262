module

public import Ecma262.Runtime.StackConstructors.Methods
public import Ecma262.Runtime.ErrorFamilies.Instances

@[expose] public section

namespace Ecma262.Runtime.StackConstructors
open ReferenceRecords ExpressionCoverage.StaticSeries.Resources
open RegExpInstances (OrdinaryMethods)

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {δ : Dispatch} {r : Realm} {h mid last : Heap} {o first second error : ObjectId}
  {mode : Bool} {c : Cell} {s : DisposableSlots} {args : List Value} {waiter : Option AwaitOp}
  {prior current : Value}

def combined (r : Realm) (h : Heap) (error : ObjectId) (current prior : Value) :=
  let p := r.errorProto .suppressed
  ErrorFamilies.suppressedHeap (h.set error (errorCell p)) error p current prior

/-- A subsequent failure uses the intrinsic suppressed-error prototype.
It records the most recent exception first, with the previous completion
in the suppressed property. There is no message or cause property. -/
theorem combine (ordinary : OrdinaryMethods δ) (fresh : h.objects error = none)
    (r : Realm) (current prior : Value) :
    let after := combined r h error current prior
    let p := r.errorProto .suppressed
    Disposal.replace δ r (.throw prior) current h after (.ok (.throw (.object error))) ∧
      ∃ stored, after.objects error = some stored ∧ stored.base.prototype = some p ∧
      stored.errorData = true ∧ stored.base.order = [key "error", key "suppressed"] ∧
      stored.base.own (key "error") = some (StandardObjects.Attributes.data {} current) ∧
      stored.base.own (key "suppressed") = some (StandardObjects.Attributes.data {} prior) ∧
      stored.base.own (key "message") = none ∧ stored.base.own (key "cause") = none := by
  intro after p
  let allocated := h.set error (errorCell p)
  have live : allocated.objects error = some (errorCell p) := Heap.get_set ..
  have one := ErrorFamilies.add (name := key "error") ordinary live rfl rfl rfl rfl current
  have two := ErrorFamilies.add (name := key "suppressed") ordinary
    (Heap.get_set allocated error (RealmStages.data (errorCell p) (key "error") current))
    rfl rfl rfl rfl prior
  rw [←ErrorFamilies.run_put] at one two
  refine ⟨?_,ErrorFamilies.suppressedCell p current prior,Heap.get_set ..,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact .inl ⟨allocated,error,⟨_,fresh,rfl,rfl⟩,
    .inl ⟨_,(),one,.inl ⟨_,(),two,rfl,rfl⟩⟩⟩

/-- Two deferred callbacks both throw before returning. This applies
also to async stacks since a synchronously throwing callback skips Await.
The callback registered first runs last and supplies the primary error. -/
theorem two_errors (ordinary : OrdinaryMethods δ)
    (found : h.objects o = some c) (brand : c.stackSlots mode = some s) (pending : s.disposed = false)
    (items : s.resources = [callback mode first,callback mode second])
    (late : Runs δ (mark h mode o c s) (call (.object second) .undefined) mid (.error (.thrown prior)))
    (early : Runs δ mid (call (.object first) .undefined) last (.error (.thrown current)))
    (fresh : last.objects error = none) :
    Runs δ h (disposableMethod r mode .dispose (.object o) args waiter)
      (combined r last error current prior) (.error (.thrown (.object error))) := by
  rw [dispose found brand pending,items]
  refine .inl ⟨_,.throw (.object error),?_,.done⟩
  have secondCall : dispatchCall δ (.object second) .undefined [] (mark h mode o c s)
      mid (.error (.thrown prior)) := by rw [←run_call]; exact late
  have firstCall : dispatchCall δ (.object first) .undefined [] mid
      last (.error (.thrown current)) := by rw [←run_call]; exact early
  simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,Disposal.walk,
    callback,Bool.and_false,Bool.false_and,Bool.false_eq_true,ite_false]
  refine ⟨_,_,secondCall,.inl ⟨mid,prior,.done,
    .inl ⟨mid,.throw prior,⟨rfl,rfl⟩,?_⟩⟩⟩
  exact ⟨_,_,firstCall,.inl ⟨last,current,.done,
    .inl ⟨_,_,(combine ordinary fresh r current prior).1,rfl,rfl⟩⟩⟩

end Ecma262.Runtime.StackConstructors
