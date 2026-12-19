module

public import Ecma262.Runtime.DestructuringAudit.Targets

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DestructuringAudit
open ReferenceRecords ArgumentAudit

variable {δ : Dispatch} {r : Realm} {strict : Bool} {env : Option EnvId}

def define (δ : Dispatch) (obj : ObjectId) (k : Key) (v : Value) : Effect Unit :=
  followed (method δ obj (.defineOwn k (dataDescriptor v))) fun ok =>
    if ok then success () else ReferenceRecords.failure .typeError

theorem run_define (obj : ObjectId) (k : Key) (v : Value) :
    run δ (createDataPropertyOrThrow obj k v) = define δ obj k v := by
  simp only [createDataPropertyOrThrow,checkSuccess,createDataProperty,define,Bind.bind,
    run_bind,run_invoke]
  congr 1
  funext ok
  cases ok
  · exact run_raise _
  · exact run_done _

/-- CopyDataProperties. Exclusions suppress even the descriptor lookup.
For each remaining own key, the descriptor and value are read from
the current heap, so effects at an earlier key remain observable. -/
def copyOne (δ : Dispatch) (dst src : ObjectId) (excluded : List Key) (k : Key) : Effect Unit :=
  if k ∈ excluded then success () else
    followed (method δ src (.own k)) fun desc =>
      if desc.any Property.enumerable then
        followed (method δ src (.get k (.object src))) (define δ dst k)
      else success ()

def copyKeys (δ : Dispatch) (dst src : ObjectId) (excluded : List Key) :
    List Key → Effect Unit
  | [] => success ()
  | k :: ks => followed (copyOne δ dst src excluded k) fun _ => copyKeys δ dst src excluded ks

def copy (δ : Dispatch) (r : Realm) (dst : ObjectId) (source : Value)
    (excluded : List Key) : Effect Unit :=
  if source = .null ∨ source = .undefined then success () else
    followed (objectFor r source) fun src =>
    followed (method δ src .ownKeys) (copyKeys δ dst src excluded)

private def copying (dst src : ObjectId) (excluded : List Key) (keys : List Key) :
    Program Unit := do
  for k in keys do
    if k ∉ excluded then
      if (← invoke src (.own k)).any Property.enumerable then
        createDataPropertyOrThrow dst k (← Runtime.get src k)

private theorem run_keys (dst src : ObjectId) (excluded keys : List Key) :
    run δ (copying dst src excluded keys) = copyKeys δ dst src excluded keys := by
  induction keys with
  | nil => exact run_done _
  | cons k ks ih =>
    unfold copying at *
    rw [List.forIn_cons]
    simp only [Bind.bind,Program.bind_assoc,copyKeys,copyOne]
    by_cases skip : k ∈ excluded
    · simp only [skip,not_true,ite_false,ite_true,followed_success]
      exact ih
    · simp only [skip,not_false_eq_true,ite_true,ite_false,Program.bind_assoc,run_bind,run_invoke,followed_assoc]
      congr 1
      funext desc
      simp only [Bind.bind,run_bind,pure,run_done] at ih
      split
      · simp only [Runtime.get,run_bind,run_invoke,run_define,pure,run_done,followed_success,
          followed_assoc]
        congr 1
        funext value
        congr 1
        funext _
        exact ih
      · simp only [pure,run_done,followed_success]; exact ih

theorem run_copy (dst : ObjectId) (source : Value) (excluded : List Key) :
    run δ (copyDataProperties r dst source excluded) = copy δ r dst source excluded := by
  unfold copyDataProperties copyEnumerable copy
  split
  · exact run_done _
  rw [show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,run_bind,run_object]
  congr 1
  funext src
  rw [show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,run_bind,run_invoke]
  congr 1
  funext keys
  exact run_keys _ _ _ _

def keyed (δ : Dispatch) (r : Realm) (strict : Bool) (env : Option EnvId)
    (e : PatternElement) (source : Value) (k : Key) : Effect Unit :=
  followed (target δ r strict env e.target) fun lhs =>
  followed (objectFor r source) fun obj =>
  followed (method δ obj (.get k source)) (receive δ r env e lhs)

theorem run_keyed (e : PatternElement) (source : Value) (k : Key) :
    run δ (Destructuring.keyed r strict env e source k) = keyed δ r strict env e source k := by
  simp only [Destructuring.keyed,keyed,getV,Bind.bind,Program.bind_assoc,run_bind,run_prepare,
    run_object,run_invoke,run_default,run_store]
  rfl

/-- Property(BindingInitialization / DestructuringAssignmentEvaluation).
Property-name expressions run before target preparation. Exclusion keys
are appended in encounter order, including repeated String and Symbol keys. -/
def properties (δ : Dispatch) (r : Realm) (strict : Bool) (env : Option EnvId)
    (source : Value) : List PatternProperty → List Key → Effect (List Key)
  | [], seen => success seen
  | p :: ps, seen =>
    followed (run δ p.name.eval) fun k =>
    followed (keyed δ r strict env p.element source k) fun _ =>
      properties δ r strict env source ps (seen ++ [k])

private def loop (r : Realm) (strict : Bool) (env : Option EnvId) (source : Value)
    (ps : List PatternProperty) (rev : List Key) : Program (List Key) := do
  let mut keys := rev
  for p in ps do
    let k ← p.name.eval
    Destructuring.keyed r strict env p.element source k
    keys := k :: keys
  return keys.reverse

private theorem run_loop (source : Value) (ps : List PatternProperty) (rev : List Key) :
    run δ (loop r strict env source ps rev) =
      properties δ r strict env source ps rev.reverse := by
  induction ps generalizing rev with
  | nil => exact run_done _
  | cons p ps ih =>
    unfold loop
    simp only [List.forIn_cons,properties,Bind.bind,pure,Program.bind_assoc,run_bind,run_keyed,run_done,
      followed_success]
    congr 1
    funext k
    congr 1
    funext _
    simpa only [loop,List.reverse_cons,Bind.bind,pure,run_bind,run_done] using ih (k :: rev)

theorem run_properties (source : Value) (items : List PatternProperty) :
    run δ (Destructuring.properties r strict env items source) =
      properties δ r strict env source items [] :=
  run_loop source items []

def objectRest (δ : Dispatch) (r : Realm) (strict : Bool) (env : Option EnvId)
    (t : PatternTarget) (source : Value) (seen : List Key) : Effect Unit :=
  followed (target δ r strict env t) fun lhs =>
  followed (allocate (ordinaryWithSlots (some r.objectProto) [])) fun obj =>
  followed (copy δ r obj source seen) fun _ =>
    assign δ r env t lhs (.object obj)

theorem run_rest (t : PatternTarget) (source : Value) (seen : List Key) :
    run δ (Destructuring.objectRest r strict env t source seen) =
      objectRest δ r strict env t source seen := by
  simp only [Destructuring.objectRest,objectRest,ordinaryObjectCreate,ordinaryObjectCreateWithSlots,
    Bind.bind,run_bind,run_prepare,run_alloc,run_copy,run_store]

def object (δ : Dispatch) (r : Realm) (strict : Bool) (env : Option EnvId)
    (items : List PatternProperty) (rest : Option PatternTarget) (source : Value) : Effect Unit :=
  if source = .undefined ∨ source = .null then ReferenceRecords.failure .typeError
  else followed (properties δ r strict env source items []) fun keys =>
    match rest with
    | some t => objectRest δ r strict env t source keys
    | none => success ()

theorem run_object_pattern (items : List PatternProperty) (rest : Option PatternTarget)
    (source : Value) :
    run δ (Destructuring.objectPattern r strict items rest source env) =
      object δ r strict env items rest source := by
  unfold Destructuring.objectPattern object
  by_cases nullish : source = .undefined ∨ source = .null
  · rw [ite_eq_left nullish]
    rcases nullish with rfl|rfl <;> exact run_raise _
  · rw [ite_eq_right nullish]
    have coerced : source.requireObjectCoercible = .ok () := by
      cases source <;> first | rfl | simp at nullish
    rw [coerced]
    simp only [Program.fromResult,Bind.bind,pure,run_bind,run_done,followed_success,run_properties]
    cases rest <;> simp only [run_done,run_rest]

end Ecma262.Runtime.DestructuringAudit
