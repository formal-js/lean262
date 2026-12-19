module

public import Ecma262.Runtime.PromiseAudit.Intrinsic

@[expose] public section

namespace Ecma262.Runtime.PromiseElements
open ReferenceRecords PromiseAudit
open ArgumentAudit (followed_assoc)
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

variable {δ : Dispatch} {r : Realm} {kind : Combinator} {ctor resolve : ObjectId}
    {cap : PromiseCapability} {results : RecordId} {index : Nat}
    {recv next : Value} {k : Key} {args : List Value}

/-- Invoke retains the unboxed receiver for both the getter and the call. -/
def invokeValue (δ : Dispatch) (r : Realm) (recv : Value) (k : Key)
    (args : List Value) : Effect Value :=
  followed (objectFor r recv) fun o =>
  followed (method δ o (.get k recv)) fun fn =>
  dispatchCall δ fn recv args

theorem run_invokeValue :
    run δ (Runtime.invokeValue r recv k args) = invokeValue δ r recv k args := by
  simp only [Runtime.invokeValue,getV,Bind.bind,run_bind,run_object,run_invoke,
    run_call,followed_assoc,invokeValue]

/-- There is exactly one new gate per element. Both allSettled closures
capture that gate, but have opposite rejection flags. The other two
algorithms pass through a capability function without a gate. -/
def callbacks (δ : Dispatch) (r : Realm) (kind : Combinator) (cap : PromiseCapability)
    (results : RecordId) (index : Nat) : Effect (ObjectId × ObjectId) :=
  followed (fresh (.called false)) fun called =>
  let make := fun reject =>
    run δ (createPromiseClosure r (.element kind cap results called index reject) 1)
  match kind with
  | .all => followed (make false) fun yes => success (yes,cap.reject)
  | .any => followed (make true) fun no => success (cap.resolve,no)
  | .allSettled => followed (make false) fun yes =>
      followed (make true) fun no => success (yes,no)
  | .race => unavailable

theorem run_callbacks :
    run δ (PromiseCombinators.callbacks r kind cap results index) =
      callbacks δ r kind cap results index := by
  cases kind <;> simp only [PromiseCombinators.callbacks,callbacks,Bind.bind,pure,run_bind,
    run_new,run_done,run_missing]

def withResults (results : RecordId) (k : List Value → Nat → Effect α) : Effect α :=
  followed (lookup results) fun
    | .results items remaining => k items remaining
    | _ => unavailable

/-- The placeholder is observable to earlier callbacks re-entered from
the constructor's resolve. Increment the *current* remaining count,
without restoring the pre-call values. Even the Get of "then" comes
after that increment. -/
def subscribe (δ : Dispatch) (r : Realm) (kind : Combinator) (ctor : ObjectId)
    (cap : PromiseCapability) (resolve : ObjectId) (results : RecordId)
    (index : Nat) (next : Value) : Effect Nat :=
  withResults results fun items count =>
  followed (PromiseAudit.update results (.results (items ++ [.undefined]) count)) fun _ =>
  followed (dispatchCall δ (.object resolve) (.object ctor) [next]) fun promise =>
  followed (callbacks δ r kind cap results index) fun pair =>
  withResults results fun current remaining =>
  followed (PromiseAudit.update results (.results current (remaining+1))) fun _ =>
  followed (invokeValue δ r promise (key "then") [.object pair.1,.object pair.2]) fun _ =>
  success (index+1)

theorem run_subscribe :
    run δ (PromiseCombinators.subscribe r kind ctor cap resolve results index next) =
      subscribe δ r kind ctor cap resolve results index next := by
  simp only [PromiseCombinators.subscribe,subscribe,withResults,Bind.bind,run_bind,run_lookup]
  apply congrArg (followed _)
  funext p
  cases p <;> first | exact run_missing | skip
  simp only [run_bind,PromiseAudit.run_update,run_call,run_callbacks,run_lookup]
  repeat' (apply congrArg (followed _); funext x)
  cases x <;> first | exact run_missing | skip
  simp only [run_bind,PromiseAudit.run_update,run_invokeValue,pure,run_done]

end Ecma262.Runtime.PromiseElements
