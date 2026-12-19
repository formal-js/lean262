module

public import Ecma262.Runtime.ArraySplice.Schedule

@[expose] public section

namespace Ecma262.Runtime.ArrayCopy
open ReferenceRecords ArraySplice ArrayMoves
open OperatorsAudit (followed_assoc)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The target advances through holes. The underlying actions query
HasProperty before each read, with no snapshot of the source values. -/
def range (o a : ObjectId) (start dest count : Nat) : List Action :=
  (List.range' 0 count).map fun i => Action.sparse o a (start+i) (dest+i)

theorem position (offset : i < count) :
    (range o a start dest count)[i]? = some (.sparse o a (start+i) (dest+i)) := by
  simp [range,offset]

def finish (δ : Dispatch) (a : ObjectId) (length : Nat) : Effect Value :=
  followed (act δ (.length a length)) fun _ => success (.object a)

def slice (δ : Dispatch) (r : Realm) (recv start stop : Value) : Effect Value :=
  followed (ArrayPublic.receiver δ r recv) fun (o,n) =>
  followed (clamped δ r start n) fun lo =>
  followed (finishAt δ r stop n) fun hi =>
  let count := hi-lo
  followed (ArrayPublic.species δ r o count) fun a =>
  followed (steps δ (range o a lo 0 count)) fun _ => finish δ a count

variable {δ : Dispatch} {r : Realm} {o a : ObjectId} {recv start stop item : Value}
  {n lo hi k count : Nat} {h m z : Heap}

theorem run_slice : run δ (ArrayFn.slice r recv start stop) = slice δ r recv start stop := by
  simp only [ArrayFn.slice,slice,Bind.bind,pure,run_bind,ArrayPublic.run_receiver,run_clamped,
    run_finish,ArrayPublic.run_species,sparse_offset,range,finish,act,ArrayFn.setLength,
    set_eq,ArrayFn.number,run_done]

theorem slice_index (seen : ArrayPublic.receiver δ r recv h m (.ok (o,n)))
    (endAt : finishAt δ r stop n u z (.ok hi)) (inBounds : k < hi-lo) :
    lo+k < n ∧ lo+k < 2^53 ∧ k < 2^53 ∧ hi-lo < 2^53 := by
  have := ArrayPublic.bound seen
  have := finish_le endAt
  omega

/-- An explicit false spreadability flag suppresses IsArray, even on
arrays. Undefined alone requests the ordinary IsArray test. -/
def spreadable (δ : Dispatch) (r : Realm) : Value → Effect Bool
  | .object x =>
    followed (method δ x (.get (.sym r.isConcatSpreadableSymbol) (.object x))) fun flag =>
      if flag ≠ .undefined then success (flag.toBoolean r.options.web)
      else method δ x .isArray
  | _ => success false

theorem run_spreadable :
    run δ (ArrayFn.isConcatSpreadable r item) = spreadable δ r item := by
  cases item <;> simp only [ArrayFn.isConcatSpreadable,spreadable,Runtime.get,isArray,Bind.bind,pure,
    run_bind,run_invoke,run_if,run_done]

def part (δ : Dispatch) (r : Realm) (a : ObjectId) (item : Value) (n : Nat) : Effect Nat :=
  followed (spreadable δ r item) fun spread =>
    if spread then
      match item with
      | .object x =>
        followed (RegExpReplaceAudit.readLength δ r x lengthKey) fun len =>
        if n+len > 2^53-1 then failure .typeError else
          followed (steps δ (range x a 0 n len)) fun _ => success (n+len)
      | _ => unavailable
    else
      if n ≥ 2^53-1 then failure .typeError else
        followed (act δ (.insert a n item)) fun _ => success (n+1)

def collect (δ : Dispatch) (r : Realm) (a : ObjectId) : List Value → Nat → Effect Value
  | [],n => finish δ a n
  | v::vs,n => followed (part δ r a v n) fun k => collect δ r a vs k

def concat (δ : Dispatch) (r : Realm) (recv : Value) (args : List Value) : Effect Value :=
  followed (objectFor r recv) fun source =>
  followed (ArrayPublic.species δ r source 0) fun target =>
    collect δ r target (.object source :: args) 0

abbrev Cursor := Option Value × Nat

def next (n : Nat) : ForInStep Cursor := .yield (none,n)

variable {body : Value → Cursor → Program (ForInStep Cursor)}

theorem loop (items : List Value) {f : Cursor → Program Value}
    (endCase : ∀ k, run δ (f (none,k)) = finish δ a k)
    (one : ∀ x i, run δ (body x (none,i)) =
      followed (part δ r a x i) (fun k => success (next k))) :
    run δ (Program.bind (forIn items (none,n) body) f) =
      collect δ r a items n := by
  induction items generalizing n with
  | nil => exact endCase n
  | cons x xs ih =>
    simp only [List.forIn_cons,Bind.bind,Program.bind_assoc,run_bind,one,
      followed_assoc,followed_success,next,collect]
    apply congrArg (followed _)
    funext j
    rw [← run_bind]; exact ih

theorem run_concat : run δ (ArrayFn.concat r recv args) = concat δ r recv args := by
  simp only [ArrayFn.concat,concat,Bind.bind,run_bind,run_object,ArrayPublic.run_species]
  congr 1; funext source
  apply congrArg (followed _)
  funext target
  rw [← run_bind]
  apply loop
  · intro k
    simp only [ArrayFn.setLength,finish,act,ArrayFn.number,pure,run_bind,run_done,set_eq]
  intro x i
  simp only [part,run_bind,run_spreadable,followed_assoc]
  apply congrArg (followed _)
  funext flag
  cases flag
  · simp only [Bool.false_eq_true,ite_false]
    split
    · simp only [run_bind,run_raise,followed_failure]
    · simp only [run_bind,pure,run_done,run_index,createDataPropertyOrThrow,createDataProperty,
        check_eq,act,followed_assoc,followed_success,next]
  · simp only [ite_true]
    cases x <;> simp only [run_bind,run_missing]
    all_goals try solve | funext h z out; simp [followed,unavailable]
    rw [show ∀ x, run δ (lengthOfArrayLike r x) =
      RegExpReplaceAudit.readLength δ r x lengthKey from fun _ => RegExpReplaceAudit.run_length,
      followed_assoc]
    apply congrArg (followed _)
    funext len
    split <;> simp only [run_bind,run_raise,followed_failure,sparse_offset,range,pure,run_done,
      followed_assoc,followed_success,next]

end Ecma262.Runtime.ArrayCopy
