module

public import Ecma262.Runtime.ArrayFolds.Order

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrayFolds
open ReferenceRecords ArrayFn
open RegExpReplaceAudit (decimalKey readKey)
open CallAudit (followed_assoc)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- Search for a present property using live [[HasProperty]] and [[Get]]
operations. Inherited properties count. A false test does no read. -/
def probe (δ : Dispatch) (o : ObjectId) (i : Nat) : Effect (Option Value) :=
  followed (decimalKey i) fun k =>
  followed (method δ o (.has k)) fun present =>
    if present then followed (readKey δ o k) (fun v => success (some v))
    else success none

/-- No accumulator signifies that the initial argument was absent and
all earlier indices were missing. A present undefined is a real seed. -/
def advance (δ : Dispatch) (o : ObjectId) (callback : Value) (i : Nat)
    (acc : Option Value) : Option Value → Effect (Option Value)
  | none => success acc
  | some v => match acc with
    | none => success (some v)
    | some a => followed (dispatchCall δ callback .undefined [a,v,number i,.object o])
        (fun result => success (some result))

def step (δ : Dispatch) (o : ObjectId) (callback : Value) (i : Nat)
    (acc : Option Value) : Effect (Option Value) :=
  followed (probe δ o i) (advance δ o callback i acc)

def reduce (δ : Dispatch) (o : ObjectId) (callback : Value) :
    List Nat → Option Value → Effect Value
  | [],none => ReferenceRecords.failure .typeError
  | [],some v => success v
  | i :: rest,acc => followed (step δ o callback i acc) (reduce δ o callback rest)

private def update (o : ObjectId) (callback : Value) (i : Nat) (acc : Option Value) :
    Program (ForInStep (Option Value)) := do
  let k ← indexKey i
  if ← hasProperty o k then
    let v ← Runtime.get o k
    match acc with
    | none => return .yield (some v)
    | some a => return .yield (some (← call callback .undefined [a,v,number i,.object o]))
  return .yield acc

private def loop (o : ObjectId) (callback : Value) (xs : List Nat) (acc : Option Value) :
    Program Value :=
  (forIn xs acc (update o callback)).bind fun state =>
    match state with
    | some result => .done result
    | none => .raise .typeError

variable {δ : Dispatch} {r : Realm} {o : ObjectId} {n : Nat} {d : Bool}
  {callback : Value} {acc : Option Value}

private theorem actual :
    reducePresent o n d callback acc = loop o callback (indices d n) acc := by
  unfold loop
  rw [←iterations]
  simp only [reducePresent,Bind.bind,pure]
  congr 1
  funext st
  cases st <;> rfl

private theorem traverse (r : Realm) (xs : List Nat) (safe : ∀ i ∈ xs, i < 2^53) :
    run δ (loop o callback xs acc) = reduce δ o callback xs acc := by
  induction xs generalizing acc with
  | nil =>
    cases acc
    · exact run_raise _
    · exact run_done _
  | cons i rest ih =>
    have key := key_effect (δ := δ) (safe i (.head _)) r
    have tail (a) := ih (acc := a) (fun j m => safe j (.tail _ m))
    unfold loop
    rw [List.forIn_cons]
    simp only [update,Bind.bind,Program.bind_assoc,Runtime.get,hasProperty,run_bind,key,
      run_invoke,reduce,step,probe,readKey,followed_assoc]
    apply congrArg (followed _)
    funext k
    apply congrArg (followed _)
    funext present
    cases present
    · simp only [Bool.false_eq_true,ite_false,pure,run_done,followed_success,advance]
      rw [←run_bind]
      exact tail _
    · simp only [ite_true,run_bind,run_invoke,followed_assoc,followed_success]
      apply congrArg (followed _)
      funext v
      cases acc
      · simp only [pure,run_done,followed_success,advance]
        rw [←run_bind]
        exact tail _
      · simp only [pure,run_done,followed_success,advance,run_bind,run_call,followed_assoc]
        apply congrArg (followed _)
        funext result
        rw [←run_bind]
        exact tail _

theorem present (r : Realm) (safe : n < 2^53) :
    run δ (reducePresent o n d callback acc) = reduce δ o callback (indices d n) acc := by
  rw [actual]
  exact traverse r _ (fun i mem => Nat.lt_trans ((visited _ _ _).mp mem) safe)

end Ecma262.Runtime.ArrayFolds
