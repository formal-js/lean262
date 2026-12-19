module

public import Ecma262.Runtime.BinaryTypes
public import Ecma262.Runtime.Descriptor

@[expose] public section

namespace Ecma262.Runtime

def typedArrayName (element : Buffer.Element) : JSString :=
  lit element.name (by cases element with | float f => cases f <;> decide | _ => decide)

def typedArrayElementType (view : TypedArraySlots) := view.element
def typedArrayElementSize (view : TypedArraySlots) := view.element.size

def typedValue : Numeric → Value
  | .bigint z => .bigint z
  | .number n => .number n

def typedArrayConvert (r : Realm) (element : Buffer.Element) (value : Value) : Program Numeric := do
  if element.big then return .bigint (← interpret (toBigInt r.options value))
  return .number (← interpret (toNumber r.options value))

/-- A cached byte length of none denotes detached. The view slots are
immutable after initialization, even if the backing store is resized. -/
structure TypedWitness where
  obj : ObjectId
  view : TypedArraySlots
  cached : Option Nat

namespace TypedWitness

def outOfBounds (w : TypedWitness) : Bool :=
  match w.cached with
  | none => true
  | some capacity =>
    let start := w.view.byteOffset
    let stop := match w.view.arrayLength with
      | none => capacity
      | some n => start + n * w.view.element.size
    start > capacity || stop > capacity

/-- TypedArrayLength and TypedArrayByteLength are specified for an
in-bounds witness. The prototype accessors separately handle invalid views. -/
def length (w : TypedWitness) : Nat :=
  match w.view.arrayLength with
  | some n => n
  | none => (w.cached.getD 0 - w.view.byteOffset) / w.view.element.size

def byteLength (w : TypedWitness) : Nat :=
  w.view.byteLength.getD (w.length * w.view.element.size)

end TypedWitness

def typedIndex (idx : Number) : Option Nat := do
  guard idx.isIntegral
  guard (idx ≠ .negZero ∧ 0 ≤ idx.intForBits)
  return idx.intForBits.toNat

def integerIndex (idx : Number) : Bool := (typedIndex idx).any (· < 2^53)

def typedArrayFixed (view : TypedArraySlots) (b : BufferSlots) : Bool :=
  view.arrayLength.isSome && (b.fixed || b.isShared)

def typedPropertyAllowed (d : Descriptor) : Bool :=
  d.configurable != some false && d.enumerable != some false &&
  !Descriptor.isAccessor (some d) && match d.fields with
    | .data _ writable => writable != some false
    | .accessor .. => true

def typedPosition (view : TypedArraySlots) (i : Nat) : Nat :=
  i * view.element.size + view.byteOffset

def fixedTypedArray (buffer : ObjectId) (element : Buffer.Element) (offset length : Nat) :
    TypedArraySlots :=
  ⟨buffer,element,offset,some (length * element.size),some length⟩

/-- The offset alignment check in InitializeTypedArrayFromArrayBuffer
precedes length conversion. The remaining size checks occur after it. -/
def typedArrayLayout (buffer : ObjectId) (element : Buffer.Element) (fixed : Bool)
    (capacity offset : Nat) (requested : Option Nat) : Result TypedArraySlots := do
  match requested with
  | some n =>
    if offset + n * element.size > capacity then throw .rangeError
    return fixedTypedArray buffer element offset n
  | none =>
    if !fixed then
      if offset > capacity then throw .rangeError
      return ⟨buffer,element,offset,none,none⟩
    if capacity % element.size ≠ 0 then throw .rangeError
    if offset > capacity then throw .rangeError
    let bytes := capacity - offset
    return ⟨buffer,element,offset,some bytes,some (bytes / element.size)⟩

end Ecma262.Runtime
