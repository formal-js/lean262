module

public import Ecma262.Runtime.DestructuringAudit.Fresh.Keys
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

def miss : FindRecord := ⟨Number.ofInt (-1),.undefined⟩
def hit (i : Nat) (v : Value) : FindRecord := ⟨Number.ofInt i,v⟩

/-- No HasProperty test in FindViaPredicate. The result of Get is held
across the callback, even if that callback mutates or deletes the key. -/
def trialWith (render : Nat → Effect Key) (δ : Dispatch) (r : Realm) (o : ObjectId) (pred thisArg : Value) (i : Nat) :
    Effect (Option FindRecord) :=
  followed (render i) fun k =>
  followed (readKey δ o k) fun v =>
  followed (dispatchCall δ pred thisArg [v,number i,.object o]) fun answer =>
  success (if answer.toBoolean r.options.web then some (hit i v) else none)

abbrev trial := trialWith decimalKey

def searchWith (render : Nat → Effect Key) (δ : Dispatch) (r : Realm) (o : ObjectId) (pred thisArg : Value) :
    List Nat → Effect FindRecord
  | [] => success miss
  | i :: rest => followed (trialWith render δ r o pred thisArg i) fun
      | some result => success result
      | none => searchWith render δ r o pred thisArg rest

abbrev search := searchWith decimalKey

/-- The abstract operation takes a mathematical length. Before any
safe-integer bound, retain ToString(𝔽(i)) rather than assuming it spells i. -/
def formattedKey (i : Nat) : Effect Key := fun h f out =>
  f = h ∧ ∃ s, Number.ToString (Number.ofInt i) decimal s ∧ out = .ok (.str s)

private abbrev State := Option FindRecord × Unit

private def probe (r : Realm) (o : ObjectId) (pred thisArg : Value) (i : Nat) (_ : State) :
    Program (ForInStep State) := do
  let v ← Runtime.get o (← indexKey i)
  let answer ← callbackAt pred thisArg o i v
  if answer.toBoolean r.options.web then return .done (some (hit i v),())
  return .yield (none,())

private def loop (r : Realm) (o : ObjectId) (pred thisArg : Value) (xs : List Nat) :
    Program FindRecord :=
  (forIn xs (none,()) (probe r o pred thisArg)).bind fun s =>
    match s.1 with
    | some record => .done record
    | none => .done miss

variable {δ : Dispatch} {r : Realm} {o : ObjectId} {n : Nat} {d : Bool}
  {pred thisArg : Value}

private theorem actual :
    findViaPredicate r o n d pred thisArg =
      (checkCallback pred).bind fun _ => loop r o pred thisArg (indices d n) := by
  unfold loop
  rw [←iterations]
  simp only [findViaPredicate,Bind.bind,miss,pure]
  congr 1
  funext x
  congr 1
  funext st
  cases st.1 <;> rfl

private theorem traverse (render : Nat → Effect Key) (xs : List Nat)
    (formats : ∀ i ∈ xs, run δ (indexKey i) = render i) :
    run δ (loop r o pred thisArg xs) = searchWith render δ r o pred thisArg xs := by
  induction xs with
  | nil => exact run_done _
  | cons i rest ih =>
    have key := formats i (.head _)
    have tail := ih (fun j m => formats j (.tail _ m))
    unfold loop
    rw [List.forIn_cons]
    simp only [probe,Bind.bind,Program.bind_assoc,Runtime.get,callbackAt,run_bind,key,run_call,
      run_invoke,searchWith,trialWith,readKey,followed_assoc,followed_success]
    apply congrArg (followed _)
    funext k
    apply congrArg (followed _)
    funext v
    apply congrArg (followed _)
    funext answer
    split <;> simp only [pure,run_done,followed_success]
    rw [←run_bind]
    exact tail

theorem via_any :
    run δ (findViaPredicate r o n d pred thisArg) =
      followed (check pred) (fun _ => searchWith formattedKey δ r o pred thisArg (indices d n)) := by
  rw [actual,run_bind,checked]
  apply congrArg (followed _)
  funext _
  apply traverse
  intro i _
  funext h f out
  exact propext (DestructuringAudit.Fresh.index_run i δ h f)

theorem via (safe : n < 2^53) :
    run δ (findViaPredicate r o n d pred thisArg) =
      followed (check pred) (fun _ => search δ r o pred thisArg (indices d n)) := by
  rw [actual,run_bind,checked]
  exact congrArg (followed _) (funext fun _ =>
    traverse _ _ (fun i mem => key_effect (Nat.lt_trans ((visited _ _ _).mp mem) safe) r))

end Ecma262.Runtime.ArrayFolds
