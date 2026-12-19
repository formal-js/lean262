module

public import Ecma262.Runtime.Binary
public import Ecma262.Runtime.ArrayBufferIds

@[expose] public section

namespace Ecma262.Runtime

def arrayBufferProperties (shared : Bool) : List (JSString × Option Nat × ArrayBufferMethod) :=
  if shared then
    [(lit "byteLength",none,.byteLength true),
     (lit "grow",some 1,.grow),
     (lit "growable",none,.growable),
     (lit "maxByteLength",none,.maxByteLength true),
     (lit "slice",some 2,.slice true)]
  else
    [(lit "byteLength",none,.byteLength false),
     (lit "detached",none,.detached),
     (lit "maxByteLength",none,.maxByteLength false),
     (lit "resizable",none,.resizable),
     (lit "resize",some 1,.resize),
     (lit "slice",some 2,.slice false),
     (lit "transfer",some 0,.transfer),
     (lit "transferToFixedLength",some 0,.transferToFixedLength)]

def arrayBufferReceiver (recv : Value) (shared : Bool) : Program (ObjectId × BufferSlots) := do
  let obj ← requireObject recv
  let some slots := (← read obj).buffer | .raise .typeError
  unless slots.isShared == shared do return ← .raise .typeError
  return (obj,slots)

def setBufferSlots (obj : ObjectId) (slots : BufferSlots) : Program Unit := do
  write obj {← read obj with buffer := some slots}

def bufferSlotNames (shared resizable : Bool) : List String :=
  if shared then
    if resizable then ["ArrayBufferData","ArrayBufferByteLengthData","ArrayBufferMaxByteLength"]
    else ["ArrayBufferData","ArrayBufferByteLength"]
  else
    ["ArrayBufferData","ArrayBufferByteLength","ArrayBufferDetachKey"] ++
      (if resizable then ["ArrayBufferMaxByteLength"] else [])

/-- Before the second allocation succeeds, [[ArrayBufferMaxByteLength]]
exists but has not been assigned. The same applies to the length data
slot of a growable SharedArrayBuffer. -/
def initializeBuffer (obj : ObjectId) (slots : BufferSlots) (names : List String) : Program Unit := do
  write obj {(← read obj).initializeSlots names with buffer := some slots}

/-- The maximum is checked before getting the constructor's prototype.
Reserving the maximum is a separate potential allocation failure. -/
def allocateArrayBuffer (r : Realm) (ctor : ObjectId) (length : Nat)
    (maxByteLength : Option Nat := none) : Program ObjectId := do
  if maxByteLength.any (length > ·) then return ← .raise .rangeError
  let obj ← ordinaryCreateFromConstructor r ctor Realm.arrayBufferProto
    (bufferSlotNames false maxByteLength.isSome)
  let block ← createByteDataBlock length
  let slots : BufferSlots := {data := some block,byteLength := length}
  initializeBuffer obj slots (bufferSlotNames false false)
  if let some cap := maxByteLength then
    reserveBytes cap false
    initializeBuffer obj {slots with maxByteLength := some cap} ["ArrayBufferMaxByteLength"]
  return obj

def allocateSharedArrayBuffer (r : Realm) (ctor : ObjectId) (length : Nat)
    (maxByteLength : Option Nat := none) : Program ObjectId := do
  if maxByteLength.any (length > ·) then return ← .raise .rangeError
  let obj ← ordinaryCreateFromConstructor r ctor Realm.sharedArrayBufferProto
    (bufferSlotNames true maxByteLength.isSome)
  let block ← createSharedByteDataBlock (maxByteLength.getD length)
  let slots : BufferSlots := {data := some block}
  initializeBuffer obj slots ["ArrayBufferData"]
  match maxByteLength with
  | some cap =>
    let lengthBlock ← createSharedByteDataBlock 8
    setSharedLength lengthBlock length
    initializeBuffer obj {slots with byteLengthBlock := some lengthBlock,maxByteLength := some cap}
      ["ArrayBufferByteLengthData","ArrayBufferMaxByteLength"]
  | none => initializeBuffer obj {slots with byteLength := length} ["ArrayBufferByteLength"]
  return obj

def getArrayBufferMaxByteLengthOption (r : Realm) (options : Value) : Program (Option Nat) := do
  let .object o := options | return none
  let maxByteLength ← get o (key "maxByteLength")
  if maxByteLength = .undefined then return none
  return some (← interpret (toIndex r.options maxByteLength))

def arrayBufferConstructor (r : Realm) (shared : Bool) (nt : Option ObjectId)
    (args : List Value) : Program ObjectId := do
  let some ctor := nt | .raise .typeError
  let length ← interpret (toIndex r.options (argument args 0))
  let maxByteLength ← getArrayBufferMaxByteLengthOption r (argument args 1)
  if shared then allocateSharedArrayBuffer r ctor length maxByteLength
  else allocateArrayBuffer r ctor length maxByteLength

/-- Empty and an explicitly provided undefined are different. SameValue
identifies NaN with NaN and distinguishes the signs of zero. -/
def detachKeyMatches (expected supplied : Option Value) : Bool :=
  match expected,supplied with
  | none,none => true
  | some x,some y => Value.sameValue x y
  | _,_ => false

def detachedSlots (b : BufferSlots) : BufferSlots :=
  {b with data := none,byteLength := 0}

def detachArrayBuffer (obj : ObjectId) (key : Option Value := none) : Program Unit := do
  let slots ← bufferSlots obj
  if slots.isShared then return ← required none
  unless detachKeyMatches slots.detachKey key do return ← .raise .typeError
  setBufferSlots obj (detachedSlots slots)

/-- Copying to a local block updates the owning object's byte list.
Writes to a shared block already occurred as shared-memory events. -/
def copyIntoBuffer (target : ObjectId) (source : DataBlock) (offset count : Nat) : Program Unit := do
  let dst ← bufferSlots target
  let result ← copyDataBlockBytes (← required dst.data) 0 source offset count
  unless dst.isShared do setBufferSlots target {dst with data := some result}

def cloneArrayBuffer (r : Realm) (source : ObjectId) (offset length : Nat) : Program ObjectId := do
  let src ← bufferSlots source
  if src.detached then return ← required none
  let target ← allocateArrayBuffer r r.arrayBufferConstructor length
  copyIntoBuffer target (← required src.data) offset length
  return target

def arrayBufferCopyAndDetach (r : Realm) (recv newLength : Value)
    (preserve : Bool) : Program ObjectId := do
  let (obj,initial) ← arrayBufferReceiver recv false
  let length ← if newLength = .undefined then pure initial.byteLength
    else interpret (toIndex r.options newLength)
  -- ToIndex may have detached or resized the source.
  let src ← bufferSlots obj
  if src.detached || src.detachKey.isSome then return ← .raise .typeError
  let cap := if preserve then src.maxByteLength else none
  let target ← allocateArrayBuffer r r.arrayBufferConstructor length cap
  copyIntoBuffer target (← required src.data) 0 (min length src.byteLength)
  detachArrayBuffer obj
  return target

def hostResizeArrayBuffer (obj : ObjectId) (length : Nat) : Program Bool :=
  .issue (.resizeBuffer obj length)

def hostGrowSharedArrayBuffer (obj : ObjectId) (length : Nat) : Program Bool :=
  .issue (.growBuffer obj length)

def resizeArrayBuffer (r : Realm) (recv newLength : Value) : Program Value := do
  let (obj,initial) ← arrayBufferReceiver recv false
  let some _ := initial.maxByteLength | .raise .typeError
  let length ← interpret (toIndex r.options newLength)
  let src ← bufferSlots obj
  if src.detached then return ← .raise .typeError
  let cap ← required src.maxByteLength
  if length > cap then return ← .raise .rangeError
  if ← hostResizeArrayBuffer obj length then return .undefined
  let src ← bufferSlots obj
  let .packed old ← required src.data | required none
  let fresh ← createByteDataBlock length
  let block ← copyDataBlockBytes fresh 0 (.packed old) 0 (min length src.byteLength)
  -- A conversion callback can run while Atomics.compareExchange holds the old block.
  setBufferSlots obj {src with data := some block,byteLength := length,retired := src.retired ++ [old.view]}
  return .undefined

inductive GrowthStep where
  | unchanged | invalid | compareExchange (delta : Nat)
  deriving DecidableEq, Repr

def growthStep (current requested cap : Nat) : GrowthStep :=
  if requested = current then .unchanged
  else if requested < current ∨ requested > cap then .invalid
  else .compareExchange (requested-current)

/-- A failed compare-exchange supplies the next observation. In particular,
the range checks and the delta allocation check are repeated after a race. -/
def growSharedArrayBuffer (r : Realm) (recv newLength : Value) : Program Value := do
  let (obj,slots) ← arrayBufferReceiver recv true
  let some _ := slots.maxByteLength | .raise .typeError
  let length ← interpret (toIndex r.options newLength)
  if ← hostGrowSharedArrayBuffer obj length then return .undefined
  let little ← agentLittleEndian
  let slots ← bufferSlots obj
  -- Only slot presence was tested before conversion. The default loop
  -- uses both fields of the buffer after the host has declined to grow it.
  let some cap := slots.maxByteLength | required none
  let block ← required slots.byteLengthBlock
  let initial ← getRawBytesFromSharedBlock block 0 .u64 true .sc
  let replacement := encodeLength length little
  Program.repeatFrom initial fun expected => do
    let current ← decodeLength expected little
    match growthStep current length cap with
    | .unchanged => return .inr .undefined
    | .invalid => .raise .rangeError
    | .compareExchange delta =>
      reserveBytes delta true
      let observed ← atomicCompareExchangeInSharedBlock block 0 8 expected replacement
      if Buffer.byteListEqual observed expected then return .inr .undefined
      return .inl observed

def sameSharedBlock (a b : BufferSlots) : Bool :=
  match a.data,b.data with
  | some (.shared x _),some (.shared y _) => x == y
  | _,_ => false

def sliceArrayBuffer (r : Realm) (shared : Bool) (recv start stop : Value) : Program Value := do
  let (obj,initial) ← arrayBufferReceiver recv shared
  if initial.detached then return ← .raise .typeError
  let length ← if shared then arrayBufferByteLength obj .sc else pure initial.byteLength
  let first ← interpret (toClampedIndex r.options start length)
  let last ← if stop = .undefined then pure length else interpret (toClampedIndex r.options stop length)
  let requested := last - first
  let fallback := if shared then r.sharedArrayBufferConstructor else r.arrayBufferConstructor
  let ctor ← speciesConstructor r obj fallback
  let target ← construct ctor [.number (Number.ofInt requested)]
  let (_,dst) ← arrayBufferReceiver (.object target) shared
  if shared then
    if sameSharedBlock initial dst then return ← .raise .typeError
    if (← arrayBufferByteLength target .sc) < requested then return ← .raise .typeError
    copyIntoBuffer target (← required initial.data) first requested
  else
    if dst.detached || target == obj || dst.byteLength < requested then return ← .raise .typeError
    -- Coercion and species construction can resize or detach the source.
    let src ← bufferSlots obj
    if src.detached then return ← .raise .typeError
    if first < src.byteLength then
      copyIntoBuffer target (← required src.data) first (min requested (src.byteLength-first))
  return .object target

/-- IsView observes the presence of the slot, including the period
before a constructor writes the backing buffer. -/
def Cell.hasViewedBuffer (cell : Cell) : Bool :=
  cell.typedArray.isSome || cell.dataView.isSome || cell.pendingTyped.isSome ||
    cell.undefinedSlots.contains "ViewedArrayBuffer"

def arrayBufferIsView (arg : Value) : Program Bool := do
  let .object o := arg | return false
  let cell ← read o
  return cell.hasViewedBuffer

def maxByteLengthValue (slots : BufferSlots) : Nat :=
  if slots.detached then 0 else slots.maxByteLength.getD slots.byteLength

def arrayBufferMethod (r : Realm) (op : ArrayBufferMethod) (recv : Value)
    (args : List Value) : Program Value := do
  let a := argument args 0
  match op with
  | .isView => return .boolean (← arrayBufferIsView a)
  | .byteLength shared =>
    let (obj,slots) ← arrayBufferReceiver recv shared
    if slots.detached then return .number .zero
    let n ← if shared then arrayBufferByteLength obj .sc else pure slots.byteLength
    return .number (Number.ofInt n)
  | .maxByteLength shared =>
    let (_,slots) ← arrayBufferReceiver recv shared
    return .number (Number.ofInt (maxByteLengthValue slots))
  | .detached => return .boolean (← arrayBufferReceiver recv false).2.detached
  | .resizable => return .boolean (!(← arrayBufferReceiver recv false).2.fixed)
  | .growable => return .boolean (!(← arrayBufferReceiver recv true).2.fixed)
  | .resize => resizeArrayBuffer r recv a
  | .grow => growSharedArrayBuffer r recv a
  | .slice shared => sliceArrayBuffer r shared recv a (argument args 1)
  | .transfer | .transferToFixedLength =>
    return .object (← arrayBufferCopyAndDetach r recv a (op == .transfer))

end Ecma262.Runtime
