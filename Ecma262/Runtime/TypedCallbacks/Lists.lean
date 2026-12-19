module

public import Ecma262.Runtime.ArrayFrom.Base
public import Ecma262.Runtime.TypedPublic
public import Ecma262.Runtime.ArrayCallbacks.Calls

@[expose] public section

namespace Ecma262.Runtime.TypedCallbacks
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {o t fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv ctor items cb thisArg v answer : Value} {i n len next : Nat} {it : IteratorRecord}

open ArrayFrom (mapped run_map)
open TypedFn
variable {xs : List Value}

/-- Construction takes place after iteration for %TypedArray%.from,
after selection for filter, and before the first indexed read for map. -/
def species (δ : Dispatch) (r : Realm) (obj : ObjectId) (n : Nat) : Effect ObjectId :=
  run δ (typedArraySpeciesCreate r obj [.number (.ofInt n)])

def create (δ : Dispatch) (ctor : ObjectId) (n : Nat) : Effect ObjectId :=
  run δ (typedArrayCreateFromConstructor ctor [.number (.ofInt n)])

/-- Writes convert even when a preceding callback detached the destination.
The validity check in TypedArraySetElement follows the conversion. -/
def store (δ : Dispatch) (r : Realm) (t : ObjectId) (i : Nat) (v : Value) : Effect Unit :=
  run δ (typedArraySetElement r t (.ofInt i) v)

/-- A list already fully materialized. The identity-mapper case serves
both filter and %TypedArray%.of. No final Set of "length" occurs. -/
def emit (δ : Dispatch) (r : Realm) (t : ObjectId) (mapper thisArg : Value)
    (i : Nat) : List Value → Effect Value
  | [] => success (.object t)
  | v :: rest =>
    followed (mapped δ mapper thisArg v i) fun answer =>
    followed (store δ r t i answer) fun _ =>
    emit δ r t mapper thisArg (i+1) rest

def mappedList (r : Realm) (t : ObjectId) (mapper thisArg : Value) (i : Nat)
    (xs : List Value) : Program Value := do
  for (v,k) in xs.zipIdx i do
    setElement r t k (← arrayFromMap mapper thisArg v k)
  return .object t

theorem mapped_step : mappedList r t cb thisArg i (v :: xs) = (do
    setElement r t i (← arrayFromMap cb thisArg v i)
    mappedList r t cb thisArg (i+1) xs) := by
  simp only [mappedList,List.zipIdx_cons,List.forIn_cons,Bind.bind,Program.bind_assoc]
  rfl

theorem run_mapped :
    run δ (mappedList r t cb thisArg i xs) = emit δ r t cb thisArg i xs := by
  induction xs generalizing i with
  | nil => exact run_done _
  | cons v xs ih =>
    rw [mapped_step,emit]
    simp only [Bind.bind,run_bind,run_map,ih,store,setElement]

theorem run_write :
    run δ (writeList r t xs) = emit δ r t .undefined .undefined 0 xs := by
  rw [← run_mapped]
  simp only [writeList,mappedList,arrayFromMap,ite_true]
  rfl

theorem emit_empty : emit δ r t cb thisArg i [] = success (.object t) := rfl

theorem emit_cons : emit δ r t .undefined thisArg i (v :: xs) =
    followed (store δ r t i v) (fun _ => emit δ r t .undefined thisArg (i+1) xs) := by
  simp only [emit,mapped,ite_true,followed_success]

end Ecma262.Runtime.TypedCallbacks
