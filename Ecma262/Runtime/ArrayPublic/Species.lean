module

public import Ecma262.Runtime.ArgumentAudit.Iterator
public import Ecma262.Runtime.ArrayInstances
public import Ecma262.Runtime.ObjectBuiltins

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrayPublic

open ReferenceRecords
open ArgumentAudit (expectObject run_object_required)
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

variable {δ : Dispatch} {r : Realm} {h final : Heap} {o : ObjectId} {n : Nat}

namespace Species

/-- The default allocation has a 32-bit length limit. A custom constructor
instead receives the requested length as its sole argument. -/
def ordinary (r : Realm) (n : Nat) : Effect ObjectId :=
  if n > 2^32 - 1 then ReferenceRecords.failure .rangeError
  else allocate (ArrayInstances.initial r n)

theorem run_ordinary : run δ (arrayCreate r n) = ordinary r n := by
  simp only [arrayCreate,ordinary,show 2^32-1 = (4294967295 : Nat) from rfl]
  split
  · exact run_raise _
  · exact run_alloc _

def normalized (δ : Dispatch) (r : Realm) (ctor : Value) : Effect Value :=
  followed (slot Cell.constructor ctor) fun yes =>
    if yes then
      followed (expectObject ctor) fun c =>
      followed (run δ (getFunctionRealm r c)) fun other =>
        success (if other.identity ≠ r.identity ∧ ctor = .object other.arrayConstructor
          then .undefined else ctor)
    else success ctor

def selected (δ : Dispatch) (r : Realm) (v : Value) : Effect Value :=
  match v with
  | .object f =>
    followed (method δ f (.get (.sym r.speciesSymbol) (.object f))) fun item =>
      success (if item = .null then .undefined else item)
  | _ => success v

def instantiate (δ : Dispatch) (r : Realm) (n : Nat) (ctor : Value) : Effect ObjectId :=
  if ctor = .undefined then ordinary r n else
    followed (slot Cell.constructor ctor) fun yes =>
    if yes then
      followed (expectObject ctor) fun c =>
        method δ c (.construct [.number (.ofInt n)] c)
    else ReferenceRecords.failure .typeError

private def adjust (r : Realm) (ctor : Value) : Program Value := do
  if ← isConstructor ctor then
    let other ← getFunctionRealm r (← requireObject ctor)
    if other.identity ≠ r.identity ∧ ctor = .object other.arrayConstructor then
      return .undefined
  return ctor

private def lookup (r : Realm) (v : Value) : Program Value := do
  if let .object f := v then
    let item ← get f (.sym r.speciesSymbol)
    return if item = .null then .undefined else item
  return v

private def create (r : Realm) (n : Nat) (ctor : Value) : Program ObjectId := do
  if ctor = .undefined then return ← arrayCreate r n
  unless ← isConstructor ctor do return ← .raise .typeError
  construct (← requireObject ctor) [.number (Number.ofInt n)]

private theorem adjusted : run δ (adjust r ctor) = normalized δ r ctor := by
  simp only [adjust,normalized,Bind.bind,pure,run_bind,run_constructor,run_if,run_done,
    run_object_required]
  apply congrArg (followed _)
  funext yes
  cases yes
  · rfl
  simp only [ite_true]
  apply congrArg (followed _)
  funext fn
  apply congrArg (followed _)
  funext realm
  split <;> rfl

private theorem looked : run δ (lookup r ctor) = selected δ r ctor := by
  cases ctor <;> simp only [lookup,selected,Runtime.get,Bind.bind,pure,run_bind,run_done,run_invoke]

private theorem created : run δ (create r n ctor) = instantiate δ r n ctor := by
  simp only [create,instantiate,Bind.bind,run_if,run_bind,run_raise,run_ordinary,
    run_constructor,run_object_required,construct,Option.getD_none,run_invoke]

private def steps (r : Realm) (o : ObjectId) (n : Nat) : Program ObjectId := do
  unless ← isArray (.object o) do return ← arrayCreate r n
  let ctor ← get o (key "constructor")
  let adjusted ← adjust r ctor
  let chosen ← lookup r adjusted
  create r n chosen

private theorem program : arraySpeciesCreate r o n = steps r o n := by
  simp only [steps,arraySpeciesCreate,Bind.bind]
  congr 1
  funext yes
  cases yes
  · rfl
  simp only [ite_true]
  congr 1
  funext ctor
  simp only [adjust,Program.bind_assoc,Bind.bind]
  congr 1
  funext ok
  have done {α β} (v : α) (k : α → Program β) : Program.bind (pure v) k = k v := rfl
  cases ok
  case true =>
    simp only [ite_true,Program.bind_assoc]
    congr 1
    funext fn
    congr 1
    funext realm
    split
    · rfl
    · cases ctor <;> try rfl
      simp only [lookup,Bind.bind,Program.bind_assoc,done]
      congr 1
      funext v
      split <;> rfl
  case false =>
    cases ctor <;> try rfl
    simp only [Bool.false_eq_true,ite_false,lookup,Bind.bind,Program.bind_assoc,done]
    congr 1
    funext v
    split <;> rfl

end Species

open Species

/-- ArraySpeciesCreate in the active method realm, including the foreign
intrinsic Array check, a live species Get and a possibly effectful or
abrupt [[Construct]]. There is no Array check on the result. -/
def species (δ : Dispatch) (r : Realm) (o : ObjectId) (n : Nat) : Effect ObjectId :=
  followed (method δ o .isArray) fun array =>
  if array then
    followed (method δ o (.get (key "constructor") (.object o))) fun ctor =>
    followed (normalized δ r ctor) fun adjusted =>
    followed (selected δ r adjusted) fun chosen =>
    instantiate δ r n chosen
  else ordinary r n

theorem run_species : run δ (arraySpeciesCreate r o n) = species δ r o n := by
  rw [Species.program]
  simp only [Species.steps,species,isArray,Runtime.get,Bind.bind,run_bind,run_invoke,run_if,
    adjusted,looked,created,run_ordinary]

end Ecma262.Runtime.ArrayPublic
