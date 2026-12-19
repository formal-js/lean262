module

public import Ecma262.Runtime.TypedSet.Transfer
public import Ecma262.Runtime.TypedIndex.Validation

@[expose] public section

namespace Ecma262.Runtime.TypedSet
open ReferenceRecords OperatorsAudit
open RegExpReplaceAudit (decimalKey run_decimal readLength run_length length_bound readKey)
open TypedIndex (bounds run_bounds slots run_slots valid convert run_set)
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {δ : Dispatch} {r : Realm} {dst src : ObjectId} {offset : Option Nat}
    {source : Value} {n i : Nat} {d s : TypedWitness}

/-- Conversion may detach or resize the target, so even an element of a
previously validated range needs a fresh, unordered validity check. -/
def writeElement (δ : Dispatch) (r : Realm) (dst : ObjectId) (x : Number) (v : Value) :=
  followed (slots dst) fun view =>
  followed (convert δ r view.element v) fun numeric =>
  followed (valid δ dst x) fun yes =>
    if yes then store δ view.buffer (typedPosition view x.intForBits.toNat) view.element numeric
    else success ()

theorem run_element (x : Number) (v : Value) :
    run δ (typedArraySetElement r dst x v) = writeElement δ r dst x v := by
  simp only [run_set,TypedIndex.setElement,writeElement,run_store]

def fromIndex (δ : Dispatch) (r : Realm) (dst src : ObjectId) (start i : Nat) :=
  followed (decimalKey i) fun key =>
  followed (readKey δ src key) fun v =>
  writeElement δ r dst (Number.ofInt ((start+i : Nat) : Int)) v

def arrayLike (δ : Dispatch) (r : Realm) (dst : ObjectId) (offset : Option Nat) (source : Value) :=
  followed (bounds δ dst) fun target =>
  followed (objectFor r source) fun src =>
  followed (readLength δ r src lengthKey) fun len =>
  followed (extent offset target.length len) fun start =>
  actions (fromIndex δ r dst src start) 0 len

theorem run_arrayLike :
    run δ (TypedFn.setFromArrayLike r dst offset source) = arrayLike δ r dst offset source := by
  have count (src : ObjectId) :
      run δ (lengthOfArrayLike r src) = readLength δ r src lengthKey := run_length
  simp only [TypedFn.setFromArrayLike,arrayLike,Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,Bind.bind,pure,run_bind,
    run_bounds,run_object,count,run_extent]
  apply congrArg (followed _)
  funext target
  apply congrArg (followed _)
  funext obj
  apply within
  intro len _ _ seen
  have safe := length_bound seen
  apply congrArg (followed _)
  funext start
  rw [←run_bind]
  apply run_actions
  intro k _ hi
  have key := run_decimal (δ := δ) (i := k) (by omega) r.options.roundUp
  simp only [fromIndex,readKey,TypedFn.setElement,Runtime.get,run_bind,key,run_element,run_invoke,
    run_done,ArrayMoves.yielding,followed_assoc]

/-- A pair of distinct SharedArrayBuffer wrappers can refer to a single
shared block. Equality of bytes in two local blocks does not establish
aliasing. -/
def alias (src dst : ObjectId) (source target : BufferSlots) :=
  src == dst || sameSharedBlock source target

theorem alias_iff (source target : BufferSlots) :
    alias src dst source target = true ↔ src = dst ∨ ∃ id m n,
      source.data = some (.shared id m) ∧ target.data = some (.shared id n) := by
  simp only [alias,Bool.or_eq_true,beq_iff_eq]
  apply or_congr Iff.rfl
  unfold sameSharedBlock
  cases source.data with
  | none => simp
  | some a =>
    cases target.data with
    | none => cases a <;> simp
    | some b => cases a <;> cases b <;> simp; exact eq_comm

def route (δ : Dispatch) (r : Realm) (d s : TypedWitness) (start : Nat)
    (source target : BufferSlots) :=
  let dest := start * d.view.element.size + d.view.byteOffset
  let go := fun buf first =>
    transfer δ buf d.view.buffer first dest s.view.element d.view.element s.length
  if alias s.view.buffer d.view.buffer source target then
    followed (run δ (cloneArrayBuffer r s.view.buffer s.view.byteOffset s.byteLength))
      fun copy => go copy 0
  else go s.view.buffer s.view.byteOffset

def copyTo (δ : Dispatch) (r : Realm) (d s : TypedWitness) (start : Nat) : Effect Unit :=
  if s.view.element.big ≠ d.view.element.big then ReferenceRecords.failure .typeError else
  followed (buffer s.view.buffer) fun source =>
  followed (buffer d.view.buffer) fun target =>
  route δ r d s start source target

def typed (δ : Dispatch) (r : Realm) (dst : ObjectId) (offset : Option Nat) (src : ObjectId) :=
  followed (bounds δ dst) fun d =>
  followed (bounds δ src) fun s =>
  followed (extent offset d.length s.length) (copyTo δ r d s)

theorem run_typed :
    run δ (TypedFn.setFromTypedArray r dst offset src) = typed δ r dst offset src := by
  simp only [TypedFn.setFromTypedArray,typed,Bind.bind,run_bind,run_bounds,run_extent]
  apply congrArg (followed _)
  funext d
  apply congrArg (followed _)
  funext s
  apply congrArg (followed _)
  funext start
  simp only [copyTo,bne_iff_ne,run_if,run_raise,run_bind,run_buffer]
  split
  · rfl
  apply congrArg (followed _)
  funext source
  apply congrArg (followed _)
  funext target
  simp only [route,alias,←run_transfer,copy,converted,typedPosition,Bind.bind,pure,run_if,
    run_bind,run_done,followed_success,beq_iff_eq]

end Ecma262.Runtime.TypedSet
