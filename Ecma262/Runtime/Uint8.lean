module

public import Ecma262.Runtime.Uint8Codec
public import Ecma262.Runtime.TypedArray
public import Ecma262.Runtime.Normalization

@[expose] public section

namespace Ecma262.Runtime
open Memory (Bytes)

def Uint8Method.name : Uint8Method → JSString
  | .fromBase64 => lit "fromBase64"
  | .fromHex => lit "fromHex"
  | .setFromBase64 => lit "setFromBase64"
  | .setFromHex => lit "setFromHex"
  | .toBase64 => lit "toBase64"
  | .toHex => lit "toHex"

def getOptionsObject : Value → Program ObjectId
  | .undefined => ordinaryObjectCreate none
  | .object o => return o
  | _ => .raise .typeError

inductive BooleanDefault where
  | required | undefined | boolean (b : Bool)

def getBooleanOption (r : Realm) (options : ObjectId) (property : Key)
    (mismatch : OptionMismatch) (fallback : BooleanDefault) : Program (Option Bool) := do
  let value ← get options property
  if value = .undefined then
    match fallback with
    | .required => return ← .raise .typeError
    | .undefined => return none
    | .boolean b => return some b
  if mismatch == .reject && value.kind != .boolean then return ← .raise .typeError
  return some (value.toBoolean r.options.web)

/-- This checks the brand alone. The bounds check happens after option
getters, which may detach the buffer or change a length-tracking view. -/
def validateUint8Array (v : Value) : Program ObjectId := do
  let obj ← requireObject v
  unless (← typedArraySlots obj).element = .u8 do return ← .raise .typeError
  return obj

def getUint8ArrayBytes (obj : ObjectId) : Program Bytes := do
  let w ← validateTypedArrayBounds obj .sc
  let mut rev := []
  for i in [:w.length] do
    let .number n ← getValueFromBuffer w.view.buffer (w.view.byteOffset + i) .u8 true .unordered |
      required none
    let u := n.intForBits.toNat
    let byte ← required (if h : u < 256 then some (⟨u,h⟩ : Uint8.Octet) else none)
    rev := byte :: rev
  return rev.reverse

def setUint8ArrayBytes (obj : ObjectId) (bytes : Bytes) : Program Unit := do
  let view ← typedArraySlots obj
  for (byte,i) in bytes.zipIdx do
    setValueInBuffer view.buffer (view.byteOffset + i) .u8 (.number (Number.ofInt byte.val))
      true .unordered

namespace Uint8

def alphabetOption (r : Realm) (opts : ObjectId) : Program Alphabet := do
  let some s ← getStringOption r opts (key "alphabet") .reject
    (some [lit "base64",lit "base64url"]) (.string (lit "base64")) | required none
  return if s == lit "base64url" then .url else .standard

def decodingOptions (r : Realm) (options : Value) : Program (Alphabet × LastChunkHandling) := do
  let opts ← getOptionsObject options
  let alphabet ← alphabetOption r opts
  let some mode ← getStringOption r opts (key "lastChunkHandling") .reject
    (some [lit "loose",lit "strict",lit "stop-before-partial"]) (.string (lit "loose")) |
    required none
  if mode == lit "strict" then return (alphabet,.strict)
  if mode == lit "stop-before-partial" then return (alphabet,.stopBeforePartial)
  return (alphabet,.loose)

def allocateResult (r : Realm) (result : DecodeResult) : Program Value := do
  if result.syntaxError then return ← .fail (.thrown (← thrownValue r (.fault .syntaxError)))
  let a ← allocateTypedArray r .u8 (r.typedConstructor .u8) result.bytes.length
  let buffer := (← typedArraySlots a).buffer
  let slots ← bufferSlots buffer
  let updated := {slots with data := some (.localBytes result.bytes)}
  write buffer {← read buffer with buffer := some updated}
  return .object a

/-- FromBase64 and FromHex return the error object in their record.
In-place decoding copies complete chunks before throwing that object. -/
def storeResult (r : Realm) (obj : ObjectId) (result : DecodeResult) : Program Value := do
  let error ← if result.syntaxError then do
    pure (some (← thrownValue r (.fault .syntaxError)))
    else pure none
  setUint8ArrayBytes obj result.bytes
  if let some err := error then return ← .fail (.thrown err)
  let record ← ordinaryObjectCreate (some r.objectProto)
  createDataPropertyOrThrow record (key "read") (.number (Number.ofInt result.read))
  createDataPropertyOrThrow record (key "written") (.number (Number.ofInt result.bytes.length))
  return .object record

def staticBase64 (r : Realm) (text options : Value) : Program Value := do
  let .string s := text | .raise .typeError
  let (alpha,handling) ← decodingOptions r options
  allocateResult r (fromBase64 s alpha handling)

def staticHex (r : Realm) (text : Value) : Program Value := do
  let .string s := text | .raise .typeError
  allocateResult r (fromHex s)

def setFromBase64 (r : Realm) (recv text options : Value) : Program Value := do
  let obj ← validateUint8Array recv
  let .string s := text | .raise .typeError
  let (alpha,handling) ← decodingOptions r options
  let length := (← validateTypedArrayBounds obj .sc).length
  storeResult r obj (fromBase64 s alpha handling length)

def setFromHex (r : Realm) (recv text : Value) : Program Value := do
  let obj ← validateUint8Array recv
  let .string s := text | .raise .typeError
  let length := (← validateTypedArrayBounds obj .sc).length
  storeResult r obj (fromHex s length)

def encodeBase64 (r : Realm) (recv options : Value) : Program Value := do
  let obj ← validateUint8Array recv
  let opts ← getOptionsObject options
  let alpha ← alphabetOption r opts
  let some omitPad ← getBooleanOption r opts (key "omitPadding") .coerce (.boolean false) |
    required none
  let bytes ← getUint8ArrayBytes obj
  return .string (← buildString (toBase64 alpha omitPad bytes))

def encodeHex (recv : Value) : Program Value := do
  let obj ← validateUint8Array recv
  return .string (← buildString (toHex (← getUint8ArrayBytes obj)))

end Uint8

def uint8Method (r : Realm) (op : Uint8Method) (recv : Value) (args : List Value) : Program Value :=
  let a := argument args 0
  let b := argument args 1
  match op with
  | .fromBase64 => Uint8.staticBase64 r a b
  | .fromHex => Uint8.staticHex r a
  | .setFromBase64 => Uint8.setFromBase64 r recv a b
  | .setFromHex => Uint8.setFromHex r recv a
  | .toBase64 => Uint8.encodeBase64 r recv a
  | .toHex => Uint8.encodeHex recv

end Ecma262.Runtime
