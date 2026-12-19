module

public import Ecma262.Runtime.TypedPublic
public import Ecma262.Runtime.OperatorsAudit.Binary

@[expose] public section

namespace Ecma262.Runtime.TypedIndex
open Collections (IterKind)
open ReferenceRecords
open WeakConstructors (enter)
open TypedConstructors (Abstract)
open TypedPublic (Link publicCall)
open OperatorsAudit (coercion run_coercion followed_assoc)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {args : List Value}
  {o target fn id err : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv v value search arg : Value} {kind : IterKind}
  {c backing : Cell} {i len n : Nat} {k : Key} {z : Extended}
  {view : TypedArraySlots} {b : BufferSlots} {w : TypedWitness}
local notation "dispatch" => ecmaDispatch initial opts host policy

variable {x : Number} {e : Buffer.Element} {order : Memory.Order}


def slots (o : ObjectId) : Effect TypedArraySlots := followed (objectSlot o) fun c =>
  match c.typedArray with
  | none => failure .typeError
  | some view => success view

def witness (δ : Dispatch) (o : ObjectId) (order : Memory.Order) : Effect TypedWitness :=
  followed (slots o) fun v => followed (run δ (bufferSlots v.buffer)) fun b =>
    if b.detached then success ⟨o,v,none⟩
    else followed (run δ (arrayBufferByteLength v.buffer order)) fun n => success ⟨o,v,some n⟩

def bounds (δ : Dispatch) (o : ObjectId) : Effect TypedWitness :=
  followed (witness δ o .sc) fun w => if w.outOfBounds then failure .typeError else success w

def validate (δ : Dispatch) : Value → Effect TypedWitness
  | .object o => bounds δ o
  | _ => failure .typeError

def valid (δ : Dispatch) (o : ObjectId) (x : Number) : Effect Bool :=
  followed (slots o) fun v => followed (run δ (bufferSlots v.buffer)) fun b =>
    if b.detached then success false else match typedIndex x with
    | none => success false
    | some i => followed (witness δ o .unordered) fun w => success (!w.outOfBounds && i < w.length)

def getElement (δ : Dispatch) (o : ObjectId) (x : Number) : Effect Value :=
  followed (valid δ o x) fun yes => if !yes then success .undefined
    else followed (slots o) fun v =>
      followed (run δ (getValueFromBuffer v.buffer (typedPosition v x.intForBits.toNat)
        v.element true .unordered)) fun num => success (typedValue num)

def convert (δ : Dispatch) (r : Realm) (e : Buffer.Element) (v : Value) : Effect Numeric :=
  if e.big then followed (coercion δ (toBigInt r.options v)) fun z => success (.bigint z)
  else followed (coercion δ (toNumber r.options v)) fun n => success (.number n)

/-- Conversion precedes the live validity check, including on invalid indices. -/
def setElement (δ : Dispatch) (r : Realm) (o : ObjectId) (x : Number) (v : Value) : Effect Unit :=
  followed (slots o) fun tv => followed (convert δ r tv.element v) fun num =>
  followed (valid δ o x) fun yes => if yes then
    run δ (setValueInBuffer tv.buffer (typedPosition tv x.intForBits.toNat) tv.element num true .unordered)
  else success ()

theorem run_slots : run δ (typedArraySlots o) = slots o := by
  simp only [typedArraySlots,slots,Bind.bind,run_bind,run_read]
  congr 1; funext c; cases c.typedArray <;> first | exact run_raise _ | exact run_done _

theorem run_witness :
    run δ (makeTypedArrayWithBufferWitnessRecord o order) = witness δ o order := by
  simp only [makeTypedArrayWithBufferWitnessRecord,witness,Bind.bind,run_bind,run_slots]
  congr 1; funext v; congr 1; funext b; split
  · exact run_done _
  · rw [run_bind]; congr 1; funext n; exact run_done _

theorem run_bounds : run δ (validateTypedArrayBounds o .sc) = bounds δ o := by
  simp only [validateTypedArrayBounds,bounds,Bind.bind,run_bind,run_witness]
  congr 1; funext w; split
  · simp only [run_raise]
  · exact run_done _

theorem run_validate : run δ (validateTypedArray recv .sc) = validate δ recv := by
  cases recv <;> first | exact run_bounds | exact run_raise _

theorem run_valid : run δ (isValidIntegerIndex o x) = valid δ o x := by
  simp only [isValidIntegerIndex,valid,Bind.bind,run_bind,run_slots]
  congr 1; funext v; congr 1; funext b; split
  · exact run_done _
  · cases typedIndex x
    · exact run_done _
    · rw [run_bind,run_witness]; congr 1; funext w; exact run_done _

theorem run_get : run δ (typedArrayGetElement o x) = getElement δ o x := by
  simp only [typedArrayGetElement,getElement,Bind.bind,run_bind,run_valid]
  congr 1; funext yes; cases yes
  · exact run_done _
  · simp only [Bool.not_true,Bool.false_eq_true,ite_false,ite_true,run_bind,run_slots]
    congr 1; funext v; congr 1; funext num; exact run_done _

theorem run_convert : run δ (typedArrayConvert r e v) = convert δ r e v := by
  simp only [typedArrayConvert,convert,Bind.bind]
  split <;> rw [run_bind,run_coercion] <;> congr 1 <;> funext num <;> exact run_done _

theorem run_set : run δ (typedArraySetElement r o x v) = setElement δ r o x v := by
  simp only [typedArraySetElement,setElement,Bind.bind,run_bind,run_slots,run_valid,run_convert]
  congr 1; funext tv; congr 1; funext num; congr 1; funext yes
  split
  · rfl
  · exact run_done _

end Ecma262.Runtime.TypedIndex
