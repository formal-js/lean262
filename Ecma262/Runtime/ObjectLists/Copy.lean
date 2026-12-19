module

public import Ecma262.Runtime.ObjectLists.Walk

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ObjectLists
open ReferenceRecords ArgumentAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

abbrev Writer := Key → Value → Effect Unit

/-- Unlike the enumerable string list, the copy walk includes symbols.
An exclusion suppresses even the descriptor call. The value is read
from the source after the current descriptor query, before the write. -/
def copying (δ : Dispatch) (src : ObjectId) (excluded : List Key) (put : Writer)
    (k : Key) (_ : Unit) : Effect Unit :=
  if k ∈ excluded then success () else
    followed (method δ src (.own k)) fun desc =>
      if desc.any Property.enumerable then
        followed (method δ src (.get k (.object src))) (put k)
      else success ()

def copy (δ : Dispatch) (r : Realm) (source : Value) (excluded : List Key)
    (put : Writer) : Effect Unit :=
  if source = .null ∨ source = .undefined then success () else
    followed (objectFor r source) fun src =>
    followed (method δ src .ownKeys) fun keys =>
    walk (copying δ src excluded put) keys ()

private def perform (src : ObjectId) (excluded : List Key)
    (write : Key → Value → Program Unit) (keys : List Key) : Program Unit := do
  for k in keys do
    if k ∉ excluded then
      if (← invoke src (.own k)).any Property.enumerable then write k (← Runtime.get src k)

variable {δ : Dispatch} {r : Realm} {put : Writer} {write : Key → Value → Program Unit}
  {o : ObjectId} {k : Key} {v : Value} {sources : List Value}

private theorem run_perform (writes : ∀ k v, run δ (write k v) = put k v)
    (src : ObjectId) (excluded keys : List Key) :
    run δ (perform src excluded write keys) = walk (copying δ src excluded put) keys () := by
  induction keys with
  | nil => exact run_done _
  | cons k ks ih =>
    unfold perform at *
    rw [List.forIn_cons]
    simp only [Bind.bind,Program.bind_assoc,walk,copying]
    by_cases skip : k ∈ excluded
    · simp only [skip,not_true,ite_false,ite_true,followed_success]
      exact ih
    · simp only [skip,not_false_eq_true,ite_true,ite_false,Program.bind_assoc,run_bind,
        run_invoke,followed_assoc]
      apply congrArg (followed _)
      funext desc
      simp only [Bind.bind,run_bind,pure,run_done] at ih
      split
      · simp only [Runtime.get,run_bind,run_invoke,writes,pure,run_done,followed_success,
          followed_assoc]
        exact congrArg (followed _) (funext fun _ =>
          congrArg (followed _) (funext fun _ => ih))
      · simp only [pure,run_done,followed_success]; exact ih

theorem run_copy (writes : ∀ k v, run δ (write k v) = put k v) (source : Value)
    (excluded : List Key) :
    run δ (copyEnumerable r source excluded write) = copy δ r source excluded put := by
  unfold copyEnumerable copy
  split
  · exact run_done _
  simp only [Bind.bind,run_bind,run_object,run_invoke]
  apply congrArg (followed _)
  funext src
  apply congrArg (followed _)
  funext keys
  rw [←run_bind]
  exact run_perform writes src excluded keys

def strictSet (δ : Dispatch) (target : ObjectId) (k : Key) (v : Value) : Effect Unit :=
  followed (method δ target (.set k v (.object target))) fun ok =>
    if ok then success () else ReferenceRecords.failure .typeError

theorem run_strictSet (k : Key) (v : Value) :
    run δ (set o k v true) = strictSet δ o k v := by
  simp only [set,strictSet,Bind.bind,run_bind,run_invoke]
  apply congrArg (followed _)
  funext ok
  cases ok
  · exact run_raise _
  · exact run_done _

def source (δ : Dispatch) (r : Realm) (target : ObjectId) (value : Value) (_ : Unit) :=
  copy δ r value [] (strictSet δ target)

/-- Only the target is coerced before the loop. In particular, source
objects are boxed and their key lists obtained at their own turns. -/
def assign (δ : Dispatch) (r : Realm) (target : Value) (sources : List Value) : Effect Value :=
  followed (objectFor r target) fun o =>
  followed (walk (source δ r o) sources ()) fun _ =>
    success (.object o)

private def all (r : Realm) (o : ObjectId) (sources : List Value) : Program Value := do
  for v in sources do copyEnumerable r v [] (fun k x => set o k x true)
  return .object o

private theorem run_all (sources : List Value) :
    run δ (all r o sources) =
      followed (walk (source δ r o) sources ()) (fun _ => success (.object o)) := by
  induction sources with
  | nil => rw [walk,followed_success]; exact run_done _
  | cons v vs ih =>
    unfold all at *
    simp only [List.forIn_cons,walk,Bind.bind,pure,Program.bind_assoc,
      run_bind,run_done,followed_assoc,followed_success] at *
    rw [run_copy (run_strictSet (o := o))]
    exact congrArg (followed _) (funext fun _ => ih)

theorem run_assign (target : Value) :
    run δ (ObjectFn.assign r target sources) = assign δ r target sources := by
  change run δ (Program.bind (toObject r target) (fun o => all r o sources)) = _
  simp only [run_bind,run_object,run_all,assign]

end Ecma262.Runtime.ObjectLists
