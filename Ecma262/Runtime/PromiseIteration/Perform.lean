module

public import Ecma262.Runtime.PromiseIteration.Loop
public import Ecma262.Runtime.PromiseElements.Decrement

@[expose] public section

namespace Ecma262.Runtime.PromiseIteration
open ReferenceRecords
open PromiseElements (subscribe decrement run_subscribe run_decrement run_invokeValue)
open PromiseAudit (fresh run_new)
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

variable {δ : Dispatch} {r : Realm} {it : IteratorRecord} {h f : Heap}
    {kind : Combinator} {ctor resolve : ObjectId} {cap : PromiseCapability}
    {results : RecordId} {i : Nat} {v : Value}

/-- Race directly passes the two capability functions to then. Resolve
is the function obtained once by GetPromiseResolve and is called with
the original constructor as the receiver and one argument. -/
def raceVisit (δ : Dispatch) (r : Realm) (ctor : ObjectId) (cap : PromiseCapability)
    (resolve : ObjectId) : Visitor Unit := fun _ v =>
  followed (dispatchCall δ (.object resolve) (.object ctor) [v]) fun promise =>
  followed (PromiseElements.invokeValue δ r promise (key "then")
    [.object cap.resolve,.object cap.reject]) fun _ => success ()

def race (δ : Dispatch) (r : Realm) (it : IteratorRecord) (ctor : ObjectId)
    (cap : PromiseCapability) (resolve : ObjectId) : Effect Reply :=
  iteration δ r it (raceVisit δ r ctor cap resolve) (success (.object cap.promise)) ()

theorem run_race : run δ (performPromiseRace r it ctor cap resolve) =
    race δ r it ctor cap resolve := by
  unfold performPromiseRace race
  apply run_loop
  · intro _ _
    simp only [raceVisit,pure,Bind.bind,run_bind,run_done,run_call,run_invokeValue]
  · exact run_done _

theorem race_next : raceVisit δ r ctor cap resolve () v h f (.ok ()) ↔
    ∃ m promise answer, dispatchCall δ (.object resolve) (.object ctor) [v] h m (.ok promise) ∧
      PromiseElements.invokeValue δ r promise (key "then") [.object cap.resolve,.object cap.reject]
        m f (.ok answer) := by
  simp only [raceVisit,followed_ok,success]
  constructor
  · rintro ⟨_,_,call,_,_,invoke,rfl,_⟩; exact ⟨_,_,_,call,invoke⟩
  · rintro ⟨_,_,_,call,invoke⟩; exact ⟨_,_,call,_,_,invoke,rfl,trivial⟩

theorem race_failed : raceVisit δ r ctor cap resolve () v h f (.error e) ↔
    dispatchCall δ (.object resolve) (.object ctor) [v] h f (.error e) ∨
    ∃ m promise, dispatchCall δ (.object resolve) (.object ctor) [v] h m (.ok promise) ∧
      PromiseElements.invokeValue δ r promise (key "then") [.object cap.resolve,.object cap.reject]
        m f (.error e) := by
  simp [raceVisit,followed_error,success]

def endCount (δ : Dispatch) (r : Realm) (kind : Combinator)
    (cap : PromiseCapability) (results : RecordId) : Effect Value :=
  followed (decrement δ r kind cap results none) fun _ => success (.object cap.promise)

/-- A single shared record for the empty results list and sentinel
count 1. The record identity and cached resolve method are invariant
through every call, including reentrant subscriptions. -/
def counted (δ : Dispatch) (r : Realm) (kind : Combinator) (it : IteratorRecord)
    (ctor : ObjectId) (cap : PromiseCapability) (resolve : ObjectId) : Effect Reply :=
  followed (fresh (.results [] 1)) fun results =>
    iteration δ r it (subscribe δ r kind ctor cap resolve results)
      (endCount δ r kind cap results) 0

theorem run_counted (arrays : TemplateAudit.Arrays δ) :
    run δ (PromiseCombinators.collect r kind it ctor cap resolve) =
      counted δ r kind it ctor cap resolve := by
  simp only [PromiseCombinators.collect,counted,Bind.bind,run_bind,run_new]
  apply congrArg (followed _)
  funext results
  apply run_loop
  · exact fun _ _ => run_subscribe
  · simp only [endCount,run_bind,run_decrement arrays,pure,run_done]

def perform (δ : Dispatch) (r : Realm) (kind : Combinator) (it : IteratorRecord)
    (ctor : ObjectId) (cap : PromiseCapability) (resolve : ObjectId) : Effect Reply :=
  match kind with
  | .race => race δ r it ctor cap resolve
  | _ => counted δ r kind it ctor cap resolve

theorem run_perform (arrays : TemplateAudit.Arrays δ) :
    run δ ((match kind with
      | .all => performPromiseAll
      | .allSettled => performPromiseAllSettled
      | .any => performPromiseAny
      | .race => performPromiseRace) r it ctor cap resolve) =
        perform δ r kind it ctor cap resolve := by
  cases kind <;> first | exact run_race | exact run_counted arrays

theorem counted_iff : counted δ r kind it ctor cap resolve h f out ↔
    ∃ id reply, h.promiseRecords id = none ∧ out = .ok reply ∧
      Trace δ r it (subscribe δ r kind ctor cap resolve id) (endCount δ r kind cap id)
        (PromiseAudit.store h id (.results [] 1)) 0 f reply := by
  constructor
  · rintro (⟨_,_,⟨id,space,rfl,eq⟩,reply,res,trace⟩|⟨_,⟨_,_,_,eq⟩,_⟩)
    · cases eq; exact ⟨_,_,space,res,trace⟩
    · cases eq
  · rintro ⟨id,_,space,eq,trace⟩
    exact .inl ⟨_,id,⟨_,space,rfl,rfl⟩,_,eq,trace⟩

/-- Abrupt outcomes of the perform loop are captured together with
[[Done]], never bypassing the outer rejection path. -/
theorem captured (act : perform δ r kind it ctor cap resolve h f out) :
    ∃ reply, out = .ok reply := by
  cases kind with
  | race => obtain ⟨_,eq,_⟩ := act; exact ⟨_,eq⟩
  | _ => obtain ⟨_,_,_,eq,_⟩ := counted_iff.mp act; exact ⟨_,eq⟩

end Ecma262.Runtime.PromiseIteration
