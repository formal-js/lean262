module

public import Ecma262.Runtime.PromiseElements.Subscribe
public import Ecma262.Runtime.ObjectLists.Array
public import Ecma262.Runtime.ErrorFamilies.Creation

@[expose] public section

namespace Ecma262.Runtime.PromiseElements
open ReferenceRecords PromiseAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 940000

variable {δ : Dispatch} {r : Realm} {kind : Combinator} {cap : PromiseCapability}
    {results : RecordId} {entry : Option (Nat × Value)} {items : List Value}

/-- The capability call can return an arbitrary value or throw.
The rejection argument for Promise.any is a fresh AggregateError with
a writable configurable, non-enumerable array of reasons. -/
def settle (δ : Dispatch) (r : Realm) (kind : Combinator)
    (cap : PromiseCapability) (items : List Value) : Effect Value :=
  match kind with
  | .all | .allSettled =>
    followed (ObjectLists.array r items) fun vs =>
    dispatchCall δ (.object cap.resolve) .undefined [.object vs]
  | .any =>
    followed (allocate (errorCell (r.errorProto .aggregate))) fun err =>
    followed (ObjectLists.array r items) fun reasons =>
    followed (ErrorFamilies.put δ err (key "errors") (.object reasons)) fun _ =>
    dispatchCall δ (.object cap.reject) .undefined [.object err]
  | .race => unavailable

theorem run_settle (arrays : TemplateAudit.Arrays δ) :
    run δ (PromiseCombinators.settle r kind cap items) = settle δ r kind cap items := by
  cases kind <;> simp only [PromiseCombinators.settle,settle,Bind.bind,run_bind,
    ObjectLists.run_array arrays,run_alloc,ErrorFamilies.run_put,run_call,run_missing]

def insertAt (items : List Value) : Option (Nat × Value) → Effect (List Value)
  | none => success items
  | some (index,v) =>
      if index < items.length then success (items.set index v) else unavailable

/-- A positive count is required. Both the entry write (if any) and
the decrement precede the last callback, even if it throws. The caller
uses none only for the sentinel held by the iterator itself. -/
def decrement (δ : Dispatch) (r : Realm) (kind : Combinator) (cap : PromiseCapability)
    (results : RecordId) (entry : Option (Nat × Value)) : Effect Value :=
  withResults results fun items count =>
  match count with
  | 0 => unavailable
  | n+1 =>
    followed (insertAt items entry) fun updated =>
    followed (PromiseAudit.update results (.results updated n)) fun _ =>
    if n = 0 then settle δ r kind cap updated else success .undefined

theorem run_decrement (arrays : TemplateAudit.Arrays δ) :
    run δ (PromiseCombinators.decrement r kind cap results entry) =
      decrement δ r kind cap results entry := by
  simp only [PromiseCombinators.decrement,decrement,withResults,Bind.bind,run_bind,run_lookup]
  apply congrArg (followed _)
  funext data
  cases data <;> first | exact run_missing | skip
  rename_i xs count
  cases count
  · exact run_missing
  cases entry <;> simp only [insertAt,run_bind,PromiseAudit.run_update,run_if,run_settle arrays,
    pure,run_done,run_missing]
  split <;> rfl

end Ecma262.Runtime.PromiseElements
