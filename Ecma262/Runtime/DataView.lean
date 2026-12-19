module

public import Ecma262.Runtime.Binary
public import Ecma262.Runtime.TypedArrayIds

@[expose] public section

namespace Ecma262.Runtime

def DataViewMethod.name : DataViewMethod → JSString
  | .buffer => lit "buffer"
  | .byteLength => lit "byteLength"
  | .byteOffset => lit "byteOffset"
  | .get .i64 => lit "getBigInt64"
  | .get .u64 => lit "getBigUint64"
  | .get .f16 => lit "getFloat16"
  | .get .f32 => lit "getFloat32"
  | .get .f64 => lit "getFloat64"
  | .get .i8 => lit "getInt8"
  | .get .i16 => lit "getInt16"
  | .get .i32 => lit "getInt32"
  | .get .u8 => lit "getUint8"
  | .get .u16 => lit "getUint16"
  | .get .u32 => lit "getUint32"
  | .set .i64 => lit "setBigInt64"
  | .set .u64 => lit "setBigUint64"
  | .set .f16 => lit "setFloat16"
  | .set .f32 => lit "setFloat32"
  | .set .f64 => lit "setFloat64"
  | .set .i8 => lit "setInt8"
  | .set .i16 => lit "setInt16"
  | .set .i32 => lit "setInt32"
  | .set .u8 => lit "setUint8"
  | .set .u16 => lit "setUint16"
  | .set .u32 => lit "setUint32"

/-- The view's internal slots cannot change after initialization.
The cached backing length is absent exactly when detached. -/
structure DataViewWitness where
  obj : ObjectId
  view : DataViewSlots
  cached : Option Nat

def DataViewWitness.outOfBounds (w : DataViewWitness) : Bool :=
  match w.cached with
  | none => true
  | some n =>
    let start := w.view.byteOffset
    let stop := (w.view.byteLength.map (start + ·)).getD n
    decide (start > n ∨ stop > n)

def getViewByteLength (w : DataViewWitness) (h : w.outOfBounds = false) : Nat :=
  match hcache : w.cached with
  | none => False.elim (by simp [DataViewWitness.outOfBounds,hcache] at h)
  | some n => w.view.byteLength.getD (n - w.view.byteOffset)

/-- Both public index getters return +0 for out-of-bounds views. -/
def DataViewWitness.byteLength (w : DataViewWitness) : Nat :=
  if h : w.outOfBounds = false then getViewByteLength w h else 0

def DataViewWitness.byteOffset (w : DataViewWitness) : Nat :=
  if w.outOfBounds then 0 else w.view.byteOffset

def dataViewSlots (obj : ObjectId) : Program DataViewSlots := do
  let some v := (← read obj).dataView | .raise .typeError
  return v

def makeDataViewWithBufferWitnessRecord (obj : ObjectId) (order : Memory.Order) :
    Program DataViewWitness := do
  let view ← dataViewSlots obj
  if (← bufferSlots view.buffer).detached then return ⟨obj,view,none⟩
  return ⟨obj,view,some (← arrayBufferByteLength view.buffer order)⟩

def checkedViewIndex (w : DataViewWitness) (index : Nat) (kind : Buffer.Element) :
    Result Nat :=
  if h : w.outOfBounds = false then
    if index + kind.size > getViewByteLength w h then .error .rangeError
    else .ok (w.view.byteOffset + index)
  else .error .typeError

def getViewValue (r : Realm) (recv index little : Value) (kind : Buffer.Element) :
    Program Value := do
  let obj ← requireObject recv
  let view ← dataViewSlots obj
  let offset ← interpret (toIndex r.options index)
  let endian := little.toBoolean r.options.web
  let record ← makeDataViewWithBufferWitnessRecord obj .unordered
  let i ← Program.fromResult (checkedViewIndex record offset kind)
  return typedValue (← getValueFromBuffer view.buffer i kind false .unordered (some endian))

def setViewValue (r : Realm) (recv index little : Value) (kind : Buffer.Element) (value : Value) :
    Program Unit := do
  let obj ← requireObject recv
  let view ← dataViewSlots obj
  let offset ← interpret (toIndex r.options index)
  let number ← typedArrayConvert r kind value
  let endian := little.toBoolean r.options.web
  let record ← makeDataViewWithBufferWitnessRecord obj .unordered
  let i ← Program.fromResult (checkedViewIndex record offset kind)
  setValueInBuffer view.buffer i kind number false .unordered (some endian)

/-- Offset and explicit length conversions, and the prototype lookup in
OrdinaryCreateFromConstructor, may detach or resize the buffer. Both
seq-cst length observations are retained. -/
def dataViewConstructor (r : Realm) (nt : Option ObjectId) (args : List Value) :
    Program ObjectId := do
  let some target := nt | .raise .typeError
  let buf ← requireObject (argument args 0)
  unless (← read buf).buffer.isSome do return ← .raise .typeError
  let offset ← interpret (toIndex r.options (argument args 1))
  let slots ← bufferSlots buf
  if slots.detached then return ← .raise .typeError
  let first ← arrayBufferByteLength buf .sc
  if offset > first then return ← .raise .rangeError
  let requested := argument args 2
  let size ← if requested = .undefined then
      pure (if slots.fixed then some (first - offset) else none)
    else do
      let n ← interpret (toIndex r.options requested)
      if offset + n > first then return ← .raise .rangeError
      pure (some n)
  let slotNames := ["DataView","ViewedArrayBuffer","ByteLength","ByteOffset"]
  let obj ← ordinaryCreateFromConstructor r target Realm.dataViewProto slotNames
  if (← bufferSlots buf).detached then return ← .raise .typeError
  let second ← arrayBufferByteLength buf .sc
  if offset > second then return ← .raise .rangeError
  if requested ≠ .undefined then
    let n ← required size
    if offset + n > second then return ← .raise .rangeError
  write obj {(← read obj).initializeSlots slotNames with dataView := some ⟨buf,offset,size⟩}
  return obj

def dataViewMethod (r : Realm) (op : DataViewMethod) (recv : Value) (args : List Value) :
    Program Value := do
  match op with
  | .buffer => return .object (← dataViewSlots (← requireObject recv)).buffer
  | .byteLength | .byteOffset =>
    let record ← makeDataViewWithBufferWitnessRecord (← requireObject recv) .sc
    let result := if op == .byteLength then record.byteLength else record.byteOffset
    return .number (Number.ofInt result)
  | .get k =>
    let little := if k.type.size = 1 then Value.boolean true else argument args 1
    getViewValue r recv (argument args 0) little k.type
  | .set k =>
    let little := if k.type.size = 1 then Value.boolean true else argument args 2
    setViewValue r recv (argument args 0) little k.type (argument args 1)
    return .undefined

end Ecma262.Runtime
