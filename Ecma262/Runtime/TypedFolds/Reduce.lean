module

public import Ecma262.Runtime.TypedPublic
public import Ecma262.Runtime.ArrayFolds

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.TypedFolds
open ReferenceRecords
open ArrayFolds (indices iterations check checked)
open ArrayFn (number)
open CallAudit (followed_assoc)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- A fresh read at each index. It can return undefined if a previous
callback invalidated the view. It never tests property presence. -/
def element (δ : Dispatch) (o : ObjectId) (i : Nat) : Effect Value :=
  run δ (typedArrayGetElement o (Number.ofInt i))

def combine (δ : Dispatch) (o : ObjectId) (callback : Value) (i : Nat) (acc : Value) :=
  followed (element δ o i) fun v =>
    dispatchCall δ callback .undefined [acc,v,number i,.object o]

def fold (δ : Dispatch) (o : ObjectId) (callback : Value) : List Nat → Value → Effect Value
  | [],acc => success acc
  | i :: rest,acc => followed (combine δ o callback i acc) (fold δ o callback rest)

/-- Unlike Array.prototype.reduce, the first index necessarily supplies
the omitted seed when the validated length is positive. -/
def reduction (δ : Dispatch) (o : ObjectId) (callback : Value) (xs : List Nat) :
    Option Value → Effect Value
  | some a => fold δ o callback xs a
  | none => match xs with
    | [] => ReferenceRecords.failure .typeError
    | i :: rest => followed (element δ o i) (fold δ o callback rest)

def update (o : ObjectId) (callback : Value) (i : Nat) (acc : Option Value) :
    Program (ForInStep (Option Value)) := do
  let v ← TypedFn.getElement o i
  match acc with
  | none => return .yield (some v)
  | some a => return .yield (some (← call callback .undefined [a,v,number i,.object o]))

private def loop (o : ObjectId) (callback : Value) (xs : List Nat) (acc : Option Value) :
    Program Value :=
  (forIn xs acc (update o callback)).bind fun state =>
    match state with
    | some v => .done v
    | none => .raise .typeError

variable {δ : Dispatch} {r : Realm} {o : ObjectId} {d : Bool}
  {recv callback : Value} {acc : Option Value}

private theorem actual :
    TypedFn.reduce d recv callback acc =
    Program.bind (validateTypedArray recv .sc) fun w =>
      Program.bind (ArrayFn.checkCallback callback) fun _ =>
        loop w.obj callback (indices d w.length) acc := by
  unfold loop
  simp only [←iterations,TypedFn.reduce,Bind.bind,pure]
  apply congrArg (Program.bind _)
  funext w
  apply congrArg (Program.bind _)
  funext _
  apply congrArg (Program.bind _)
  funext st
  cases st <;> rfl

private theorem traverse (xs : List Nat) :
    run δ (loop o callback xs acc) = reduction δ o callback xs acc := by
  induction xs generalizing acc with
  | nil =>
    cases acc
    · exact run_raise _
    · exact run_done _
  | cons i rest ih =>
    unfold loop
    rw [List.forIn_cons]
    cases acc
    · simp only [update,Bind.bind,Program.bind_assoc,pure,run_bind,reduction]
      apply congrArg (followed _)
      funext v
      rw [run_done,followed_success,←run_bind]
      exact ih (acc := some v)
    · simp only [update,Bind.bind,Program.bind_assoc,pure,run_bind,run_call,reduction,fold,
        combine,followed_assoc]
      apply congrArg (followed _)
      funext v
      apply congrArg (followed _)
      funext x
      rw [run_done,followed_success,←run_bind]
      exact ih (acc := some x)

theorem run_reduce :
    run δ (TypedFn.reduce d recv callback acc) =
      followed (run δ (validateTypedArray recv .sc)) fun w =>
      followed (check callback) fun _ =>
        reduction δ w.obj callback (indices d w.length) acc := by
  rw [actual]
  simp only [run_bind,checked,traverse]

end Ecma262.Runtime.TypedFolds
