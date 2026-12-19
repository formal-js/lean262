module

public import Ecma262.Runtime.PromiseElements.Reentry
public import Ecma262.Runtime.ArrayPublic

@[expose] public section

namespace Ecma262.Runtime.PromiseElements
open ReferenceRecords PromiseAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 1250000
variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {δ : Dispatch} {h f : Heap} {cap : PromiseCapability} {kind : Combinator} {results gate : RecordId}
    {index remaining : Nat} {items : List Value} {reject : Bool} {v : Value} {out : Outcome Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

def item (r : Realm) (kind : Combinator) (reject : Bool) (v : Value) :=
  if kind = .allSettled then snapshot r reject v else success v

def element (δ : Dispatch) (r : Realm) (kind : Combinator) (cap : PromiseCapability)
    (results gate : RecordId) (index : Nat) (reject : Bool) (v : Value) : Effect Value :=
  followed (lookup gate) fun
  | .called true => success .undefined
  | .called false =>
    followed (PromiseAudit.update gate (.called true)) fun _ =>
    followed (item r kind reject v) fun registered =>
    decrement δ r kind cap results (some (index,registered))
  | _ => unavailable

theorem run_element :
    run dispatch (promiseElement r kind cap results gate index reject v) =
      element dispatch r kind cap results gate index reject v := by
  simp only [promiseElement,element,Bind.bind,run_bind,run_lookup]
  apply congrArg (followed _)
  funext p
  cases p <;> first | exact run_missing | skip
  rename_i used
  cases used
  · cases kind <;> simp only [item,reduceCtorEq,ite_false,ite_true,Bool.false_eq_true,
      run_bind,PromiseAudit.run_update,run_decrement (TemplateAudit.ecma initial opts host policy),
      pure,run_done,run_snapshot,followed_success]
  · exact run_done _

/-- The actual closure invocation uses the first argument, enters
its creation realm, exposes faults and restores the caller's stack. -/
theorem invoked {fn : ObjectId} {recv : Value} {args : List Value}
    (code : Code r h fn (.promiseClosure (.element kind cap results gate index reject))) :
    Runs dispatch h (call (.object fn) recv args) f out ↔
      ArrayPublic.observe r fn (element dispatch r kind cap results gate index reject
        (argument args 0)) h f out := by
  rw [code.call_iff,active,GlobalAudit.restored,←run_element]
  cases out with
  | ok v =>
    simp only [BufferConstructors.exposed_ok,ArrayPublic.observe,WeakConstructors.enter,context,run]
    rfl
  | error e =>
    simp only [CollectionAbrupt.expose_error,ArrayPublic.observe,WeakConstructors.enter,context,run]
    constructor
    · rintro ⟨_,⟨_,_,go,pub⟩,back⟩
      exact ⟨_,_,_,go,pub,back⟩
    · rintro ⟨_,_,_,go,pub,back⟩
      exact ⟨_,⟨_,_,go,pub⟩,back⟩

theorem repeat_call (used : h.promiseRecords gate = some (.called true)) :
    Runs δ h (promiseElement r kind cap results gate index reject v) f out ↔
      f = h ∧ out = .ok .undefined := by
  simp only [promiseElement,Bind.bind,read_bind used,ite_true]
  exact EnvironmentRecords.finish_iff

theorem repeated {fn : ObjectId} {recv : Value} {args : List Value}
    (code : Code r h fn (.promiseClosure (.element kind cap results gate index reject)))
    (used : h.promiseRecords gate = some (.called true)) :
    Runs dispatch h (call (.object fn) recv args) f out ↔ f = h ∧ out = .ok .undefined := by
  rw [code.call_iff]
  change Runs dispatch h (active r fn
    (promiseElement r kind cap results gate index reject (argument args 0))) _ _ ↔ _
  rw [active,GlobalAudit.restored]
  have hit : (entered r fn h).promiseRecords gate = some (.called true) := used
  cases out with
  | ok v =>
    simp only [BufferConstructors.exposed_ok]
    constructor
    · rintro ⟨_,p,rfl⟩
      obtain ⟨rfl,eq⟩ := (repeat_call hit).mp p
      exact ⟨rfl,eq⟩
    · rintro ⟨rfl,eq⟩; exact ⟨_,(repeat_call hit).mpr ⟨rfl,eq⟩,rfl⟩
  | error e =>
    simp only [CollectionAbrupt.expose_error]
    constructor
    · rintro ⟨_,⟨_,_,p,_⟩,_⟩
      cases ((repeat_call hit).mp p).2
    · rintro ⟨_,bad⟩; cases bad

def afterCount (δ : Dispatch) (r : Realm) (kind : Combinator) (cap : PromiseCapability)
    (items : List Value) (count : Nat) : Effect Value :=
  if count = 0 then settle δ r kind cap items else success .undefined

theorem sentinel (arrays : TemplateAudit.Arrays δ)
    (found : h.promiseRecords results = some (.results items (remaining+1))) :
    Runs δ h (PromiseCombinators.decrement r kind cap results none) f out ↔
      afterCount δ r kind cap items remaining (store h results (.results items remaining)) f out := by
  rw [←run,run_decrement arrays,decrement,withResults_iff]
  constructor
  · rintro ⟨_,_,atKey,tail⟩
    cases found.symm.trans atKey
    simp only [insertAt,followed_success] at tail
    exact (update_iff found).mp tail
  · intro done
    refine ⟨_,_,found,?_⟩
    simp only [insertAt,followed_success]
    exact (update_iff found).mpr done

theorem entry (arrays : TemplateAudit.Arrays δ)
    (found : h.promiseRecords results = some (.results items (remaining+1)))
    (valid : index < items.length) :
    Runs δ h (PromiseCombinators.decrement r kind cap results (some (index,v))) f out ↔
      let updated := items.set index v
      afterCount δ r kind cap updated remaining (store h results (.results updated remaining)) f out := by
  rw [←run,run_decrement arrays,decrement,withResults_iff]
  constructor
  · rintro ⟨_,_,atKey,tail⟩
    cases found.symm.trans atKey
    simp only [insertAt,valid,ite_true,followed_success] at tail
    exact (update_iff found).mp tail
  · intro done
    refine ⟨_,_,found,?_⟩
    simp only [insertAt,valid,ite_true,followed_success]
    exact (update_iff found).mpr done

end Ecma262.Runtime.PromiseElements
