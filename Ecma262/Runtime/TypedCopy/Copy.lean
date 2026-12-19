module

public import Ecma262.Runtime.TypedCopy.Result
public import Ecma262.Runtime.TypedMoves.Steps

@[expose] public section

namespace Ecma262.Runtime.TypedCopy
open ReferenceRecords TypedIndex TypedMoves
open ArrayMoves (clamped finishAt yielding run_clamped run_finish)
open OperatorsAudit (followed_assoc)
set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {δ : Dispatch} {r : Realm} {h f : Heap} {obj src dest : ObjectId}
    {recv start stop : Value} {first last n : Nat} {w : TypedWitness} {v : TypedArraySlots}

def convertAt (δ : Dispatch) (r : Realm) (src dest : ObjectId) (first i : Nat) : Effect Unit :=
  followed (getElement δ src (.ofInt i)) fun x =>
    setElement δ r dest (.ofInt ((i-first : Nat) : Int)) x

def transfer (δ : Dispatch) (r : Realm) (w : TypedWitness) (result : ObjectId)
    (first last : Nat) (dst : TypedArraySlots) : Effect Unit :=
  if w.view.element == dst.element then
    let bytes := (last-first) * w.view.element.size
    walk (byteAt δ w.view.buffer dst.buffer (typedPosition w.view first) dst.byteOffset bytes false)
      0 bytes
  else walk (convertAt δ r w.obj result first) first (last-first)

def slice (δ : Dispatch) (r : Realm) (recv start stop : Value) : Effect Value :=
  followed (validate δ recv) fun w =>
  followed (clamped δ r start w.length) fun first =>
  followed (finishAt δ r stop w.length) fun last =>
  followed (species δ r w.obj [.number (.ofInt ((last-first : Nat) : Int))]) fun result =>
    if last-first > 0 then
      followed (bounds δ w.obj) fun after =>
      followed (slots result) fun dst =>
      followed (transfer δ r w result first (min last after.length) dst) fun _ =>
        success (.object result)
    else success (.object result)

theorem run_slice : run δ (TypedFn.slice r recv start stop) = slice δ r recv start stop := by
  simp only [TypedFn.slice,slice,Bind.bind,run_bind,run_validate,run_clamped,run_finish,run_species,
    ArrayFn.number]
  apply congrArg (followed _); funext w
  apply congrArg (followed _); funext i
  apply congrArg (followed _); funext j
  apply congrArg (followed _); funext result
  split
  · simp only [run_bind,run_bounds,run_slots]
    apply congrArg (followed _); funext after
    apply congrArg (followed _); funext dst
    unfold transfer
    split
    · simp only [run_bind,copy_bytes,pure,run_done]
    · simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.add_sub_cancel,
        Nat.div_one,pure]
      apply run_walk
      intro k
      simp only [TypedFn.setElement,TypedFn.getElement,run_bind,TypedIndex.run_get,run_set,convertAt,
        yielding,followed_assoc,run_done]
  · exact run_done _

def viewArgs (v : TypedArraySlots) (first : Nat) (count : Option Nat) : List Value :=
  [.object v.buffer,.number (.ofInt (typedPosition v first))] ++
    match count with
    | none => []
    | some n => [.number (.ofInt n)]

def choose (δ : Dispatch) (r : Realm) (obj : ObjectId) (v : TypedArraySlots)
    (first : Nat) (count : Option Nat) : Effect Value :=
  followed (species δ r obj (viewArgs v first count)) fun result => success (.object result)

def subarray (δ : Dispatch) (r : Realm) (recv start stop : Value) : Effect Value :=
  followed (ArgumentAudit.expectObject recv) fun obj =>
  followed (slots obj) fun v =>
  followed (witness δ obj .sc) fun w =>
  let size := if w.outOfBounds then 0 else w.length
  followed (clamped δ r start size) fun first =>
  if v.arrayLength.isNone && stop == .undefined then choose δ r obj v first none
  else followed (finishAt δ r stop size) fun last => choose δ r obj v first (some (last-first))

theorem run_subarray : run δ (TypedFn.subarray r recv start stop) =
    subarray δ r recv start stop := by
  simp only [TypedFn.subarray,subarray,Bind.bind,run_bind,ArgumentAudit.run_object_required,run_slots,
    run_witness,run_clamped,run_if,run_species,run_finish,choose,viewArgs,ArrayFn.number,
    List.append_nil,pure,run_done]

theorem installed_slice (ins : TypedConstructors.Abstract r h) :
    ∃ fn, TypedPublic.Link r h (lit "slice") 2 (.typedMethod .slice) fn ∧
      ∀ final out, Runs (ecmaDispatch base opts host policy) h
        (TypedPublic.publicCall r (lit "slice") recv args) final out ↔
          ArrayPublic.observe r fn (slice (ecmaDispatch base opts host policy) r recv
            (argument args 0) (argument args 1)) h final out :=
  TypedPublic.all_methods ins (by decide +kernel) run_slice

theorem installed_subarray (ins : TypedConstructors.Abstract r h) :
    ∃ fn, TypedPublic.Link r h (lit "subarray") 2 (.typedMethod .subarray) fn ∧
      ∀ final out, Runs (ecmaDispatch base opts host policy) h
        (TypedPublic.publicCall r (lit "subarray") recv args) final out ↔
          ArrayPublic.observe r fn (subarray (ecmaDispatch base opts host policy) r recv
            (argument args 0) (argument args 1)) h final out :=
  TypedPublic.all_methods ins (by decide +kernel) run_subarray

end Ecma262.Runtime.TypedCopy
