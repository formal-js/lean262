module

public import Ecma262.Runtime.ObjectLists.Array

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ObjectLists
open ReferenceRecords ArgumentAudit
open Collections (IterKind)
set_option maxRecDepth 8192
set_option maxHeartbeats 780000

/-- Only strings can reach GetOwnProperty here. The descriptor is
inspected at its own turn. The key case does not Get, and the pair
case creates a fresh two-element Array before the next inspection. -/
def collect (δ : Dispatch) (r : Realm) (o : ObjectId) (kind : IterKind)
    (k : Key) (values : List Value) : Effect (List Value) :=
  match k with
  | .sym _ => success values
  | .str s =>
    followed (method δ o (.own k)) fun desc =>
    if desc.any Property.enumerable then
      match kind with
      | .key => success (values ++ [.string s])
      | .value =>
        followed (method δ o (.get k (.object o))) fun v => success (values ++ [v])
      | .pair =>
        followed (method δ o (.get k (.object o))) fun v =>
        followed (ArrayIteration.pair r (.string s) v) fun a =>
          success (values ++ [.object a])
    else success values

def entries (δ : Dispatch) (r : Realm) (o : ObjectId) (kind : IterKind) :=
  followed (method δ o .ownKeys) fun keys => walk (collect δ r o kind) keys []

/-- Materialise results only once all user-observable queries finish. -/
def materialize (r : Realm) (xs : List Value) : Effect Value :=
  followed (array r xs) fun a => success (.object a)

def enumerate (δ : Dispatch) (r : Realm) (v : Value) (kind : IterKind) :=
  followed (objectFor r v) fun o =>
  followed (entries δ r o kind) (materialize r)

private def scanning (r : Realm) (o : ObjectId) (kind : IterKind) (keys : List Key)
    (rev : List Value) : Program (List Value) := do
  let mut out := rev
  for k in keys do
    if let .str s := k then
      if (← invoke o (.own k)).any Property.enumerable then
        match kind with
        | .key => out := .string s :: out
        | .value => out := (← Runtime.get o k) :: out
        | .pair => out := .object (← createArrayFromList r [.string s, ← Runtime.get o k]) :: out
  return out.reverse

variable {δ : Dispatch} {r : Realm} {o : ObjectId} {kind : IterKind} {v : Value} {symbols : Bool}

private theorem scanned (arrays : TemplateAudit.Arrays δ) (keys : List Key) (rev : List Value) :
    run δ (scanning r o kind keys rev) = walk (collect δ r o kind) keys rev.reverse := by
  induction keys generalizing rev with
  | nil => exact run_done _
  | cons k ks ih =>
    unfold scanning at *
    simp only [List.forIn_cons,walk]
    cases k with
    | sym s =>
      rw [collect,followed_success]
      exact ih rev
    | str s =>
      simp only [collect,Bind.bind,pure,Program.bind_assoc,run_bind,run_invoke,followed_assoc]
      apply congrArg (followed _)
      funext desc
      split
      · cases kind <;>
          simp only [Runtime.get,run_done,run_bind,run_invoke,followed_success,
            followed_assoc,ArrayIteration.pair_iff arrays]
        · simpa only [List.reverse_cons,Bind.bind,run_bind,pure,run_done] using ih (.string s :: rev)
        · apply congrArg (followed _)
          funext v
          simpa only [List.reverse_cons,Runtime.get,Bind.bind,run_bind,pure,run_done] using ih (v :: rev)
        · apply congrArg (followed _)
          funext v
          apply congrArg (followed _)
          funext a
          simpa only [List.reverse_cons,Runtime.get,Bind.bind,run_bind,pure,run_done] using ih (.object a :: rev)
      · simp only [followed_success,run_done]
        simpa only [Bind.bind,run_bind,pure,run_done] using ih rev

theorem run_entries (arrays : TemplateAudit.Arrays δ) :
    run δ (enumerableOwnProperties r o kind) = entries δ r o kind := by
  change run δ (Program.bind (invoke o .ownKeys) (fun ks => scanning r o kind ks [])) = _
  rw [run_bind,run_invoke]
  exact congrArg (followed _) (funext fun ks => scanned arrays ks [])

theorem run_enumerate (arrays : TemplateAudit.Arrays δ) :
    run δ (ObjectFn.enumerate kind r v) = enumerate δ r v kind := by
  simp only [ObjectFn.enumerate,Bind.bind,run_bind,run_object,run_entries arrays,
    run_array arrays,pure,run_done,enumerate]
  rfl

/-- GetOwnPropertyKeys filters the snapshot without descriptor lookup.
Non-enumerable and subsequently deleted keys are therefore retained. -/
def select (symbols : Bool) (keys : List Key) : List Value :=
  keys.filterMap fun
    | .sym s => if symbols then some (.symbol s) else none
    | .str s => if symbols then none else some (.string s)

def own (δ : Dispatch) (r : Realm) (v : Value) (symbols : Bool) :=
  followed (objectFor r v) fun o =>
  followed (method δ o .ownKeys) fun ks =>
  success (select symbols ks)

def listKeys (δ : Dispatch) (r : Realm) (v : Value) (symbols : Bool) :=
  followed (own δ r v symbols) (materialize r)

theorem run_own :
    run δ (getOwnPropertyKeys r v symbols) = own δ r v symbols := by
  simp only [getOwnPropertyKeys,Bind.bind,run_bind,run_object,run_invoke,pure,run_done,own,select]
  rfl

theorem run_listKeys (arrays : TemplateAudit.Arrays δ) :
    run δ (ObjectFn.listKeys symbols r v) = listKeys δ r v symbols := by
  simp only [ObjectFn.listKeys,Bind.bind,run_bind,run_own,run_array arrays,pure,
    run_done,listKeys]
  rfl

end Ecma262.Runtime.ObjectLists
