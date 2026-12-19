module

public import Ecma262.Runtime.DataView
public import Ecma262.Runtime.OperatorsAudit.Coercion

@[expose] public section

namespace Ecma262.Runtime.ViewValues
open ReferenceRecords
open OperatorsAudit (coercion run_coercion)

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

variable {δ : Dispatch} {r : Realm} {o : ObjectId} {order : Memory.Order}
  {recv value idx little : Value} {args : List Value} {k : ViewElement}

def slots (o : ObjectId) : Effect DataViewSlots :=
  followed (objectSlot o) fun c =>
    match c.dataView with
    | some v => success v
    | none => failure .typeError

def branded (recv : Value) (body : ObjectId → DataViewSlots → Effect α) : Effect α :=
  match recv with
  | .object o => followed (slots o) (body o)
  | _ => failure .typeError

def snapshot (δ : Dispatch) (o : ObjectId) (order : Memory.Order) : Effect DataViewWitness :=
  followed (slots o) fun v =>
  followed (run δ (bufferSlots v.buffer)) fun b =>
    if b.detached then success ⟨o,v,none⟩
    else followed (run δ (arrayBufferByteLength v.buffer order)) fun n => success ⟨o,v,some n⟩

theorem run_slots : run δ (dataViewSlots o) = slots o := by
  simp only [dataViewSlots,slots,Bind.bind,run_bind,run_read]
  congr 1; funext c; cases c.dataView <;> first | exact run_raise _ | exact run_done _

theorem run_snapshot :
    run δ (makeDataViewWithBufferWitnessRecord o order) = snapshot δ o order := by
  simp only [makeDataViewWithBufferWitnessRecord,snapshot,Bind.bind,run_bind,run_slots]
  congr 1; funext v; congr 1; funext b; split
  · exact run_done _
  · rw [run_bind]; congr 1; funext n; exact run_done _

def convert (δ : Dispatch) (r : Realm) (k : ViewElement) (v : Value) : Effect Numeric :=
  if k = .i64 ∨ k = .u64 then
    followed (coercion δ (toBigInt r.options v)) fun z => success (.bigint z)
  else followed (coercion δ (toNumber r.options v)) fun n => success (.number n)

theorem run_convert : run δ (typedArrayConvert r k.type value) = convert δ r k value := by
  have eq : k.type.big = true ↔ k = .i64 ∨ k = .u64 := by cases k <;> decide
  simp only [typedArrayConvert,convert,Bind.bind,eq]
  split <;> rw [run_bind,run_coercion] <;> congr 1 <;> funext num <;> exact run_done _

/-- An invalid whole view takes precedence over any index error, even for
a request that is already beyond the previous end. -/
def address (w : DataViewWitness) (j : Nat) (k : ViewElement)
    (use : Nat → Effect α) : Effect α :=
  if h : w.outOfBounds = false then
    if j + k.type.size ≤ getViewByteLength w h then use (w.view.byteOffset + j)
    else failure .rangeError
  else failure .typeError

theorem run_address (w : DataViewWitness) (j : Nat) (k : ViewElement)
    (use : Nat → Effect α) :
    followed (run δ (Program.fromResult (checkedViewIndex w j k.type))) use =
      address w j k use := by
  unfold address checkedViewIndex
  split
  · split
    · rename_i yes
      rw [ite_eq_right (Nat.not_le.mpr yes)]
      exact (congrArg (fun e => followed e use) (run_raise _)).trans (followed_failure _ _)
    · rename_i no
      rw [ite_eq_left (Nat.le_of_not_lt no)]
      exact (congrArg (fun e => followed e use) (run_done _)).trans (followed_success _ _)
  · exact (congrArg (fun e => followed e use) (run_raise _)).trans (followed_failure _ _)

/-- Keep the original buffer and the post-conversion witness separately.
An arbitrary dispatch need not preserve internal slots. In particular no
frame hypothesis is needed for the execution equations. -/
def fetch (δ : Dispatch) (r : Realm) (recv idx little : Value) (k : ViewElement) : Effect Value :=
  branded recv fun o v =>
  followed (coercion δ (toIndex r.options idx)) fun j =>
  followed (snapshot δ o .unordered) fun w =>
  address w j k fun pos =>
  followed (run δ (getValueFromBuffer v.buffer pos k.type false .unordered
    (some (little.toBoolean r.options.web)))) fun n => success (typedValue n)

def store (δ : Dispatch) (r : Realm) (recv idx little : Value) (k : ViewElement)
    (value : Value) : Effect Unit :=
  branded recv fun o v =>
  followed (coercion δ (toIndex r.options idx)) fun j =>
  followed (convert δ r k value) fun n =>
  followed (snapshot δ o .unordered) fun w =>
  address w j k fun pos =>
  run δ (setValueInBuffer v.buffer pos k.type n false .unordered
    (some (little.toBoolean r.options.web)))

theorem run_fetch : run δ (getViewValue r recv idx little k.type) = fetch δ r recv idx little k := by
  cases recv <;> try exact run_raise _
  simp only [getViewValue,Bind.bind,requireObject,run_done,followed_success,run_bind,fetch,
    branded,run_slots,run_snapshot,run_coercion]
  congr 1; funext v; congr 1; funext j; congr 1; funext w
  rw [run_address]
  congr 1; funext i; congr 1; funext n; exact run_done _

theorem run_store :
    run δ (setViewValue r recv idx little k.type value) = store δ r recv idx little k value := by
  cases recv <;> try exact run_raise _
  simp only [setViewValue,Bind.bind,requireObject,run_done,followed_success,run_bind,store,
    branded,run_slots,run_snapshot,run_coercion,run_convert]
  congr 1; funext v; congr 1; funext j; congr 1; funext n; congr 1; funext w
  rw [run_address]

def endian (k : ViewElement) (args : List Value) (i : Nat) : Value :=
  if k = .i8 ∨ k = .u8 then .boolean true else argument args i

def method (δ : Dispatch) (r : Realm) (op : DataViewMethod) (recv : Value)
    (args : List Value) : Effect Value :=
  match op with
  | .buffer => branded recv fun _ v => success (.object v.buffer)
  | .byteLength | .byteOffset =>
    match recv with
    | .object o => followed (snapshot δ o .sc) fun w =>
        success (.number (Number.ofInt (if op == .byteLength then w.byteLength else w.byteOffset)))
    | _ => failure .typeError
  | .get k => fetch δ r recv (argument args 0) (endian k args 1) k
  | .set k => followed (store δ r recv (argument args 0) (endian k args 2) k (argument args 1))
      fun _ => success .undefined

theorem endian_eq (k : ViewElement) (args : List Value) (i : Nat) :
    (if k.type.size = 1 then Value.boolean true else argument args i) = endian k args i := by
  have eq : k.type.size = 1 ↔ k = .i8 ∨ k = .u8 := by cases k <;> decide
  simp only [endian,eq]

theorem run_method {op : DataViewMethod} :
    run δ (dataViewMethod r op recv args) = method δ r op recv args := by
  cases op with
  | get k =>
    simp only [dataViewMethod,method,endian_eq,run_fetch]
  | set k =>
    simp only [dataViewMethod,method,endian_eq,Bind.bind,run_bind,run_store]
    congr 1; funext u; exact run_done _
  | buffer =>
    cases recv <;> try exact run_raise _
    simp only [dataViewMethod,method,branded,Bind.bind,requireObject,run_done,followed_success,
      run_bind,run_slots]
    congr 1; funext v; exact run_done _
  | byteLength | byteOffset =>
    cases recv <;> try exact run_raise _
    simp only [dataViewMethod,method,Bind.bind,requireObject,run_done,followed_success,
      run_bind,run_snapshot]
    congr 1; funext w; exact run_done _

end Ecma262.Runtime.ViewValues
