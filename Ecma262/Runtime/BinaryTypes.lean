module

public import Ecma262.Runtime.LocalBytes

@[expose] public section

namespace Ecma262
namespace Buffer.Element
def all : List Element :=
  [.i8, .u8, .clamped, .i16, .u16, .i32, .u32, .i64, .u64,
   .float .binary16, .float .binary32, .float .binary64]

def name : Element → String
  | .i8 => "Int8Array"
  | .u8 => "Uint8Array"
  | .clamped => "Uint8ClampedArray"
  | .i16 => "Int16Array"
  | .u16 => "Uint16Array"
  | .i32 => "Int32Array"
  | .u32 => "Uint32Array"
  | .i64 => "BigInt64Array"
  | .u64 => "BigUint64Array"
  | .float .binary16 => "Float16Array"
  | .float .binary32 => "Float32Array"
  | .float .binary64 => "Float64Array"
end Buffer.Element

namespace Runtime

inductive DataBlock where
  | packed (bytes : LocalBytes)
  | shared (id capacity : Nat)
  deriving DecidableEq

/-- Extensional list interface for local data. No choice of representation
is visible through the local byte constructor. -/
abbrev DataBlock.localBytes (xs : Memory.Bytes) := DataBlock.packed (LocalBytes.load xs)

@[simp] theorem DataBlock.localBytes_inj {xs ys : Memory.Bytes} :
    DataBlock.localBytes xs = DataBlock.localBytes ys ↔ xs = ys := by
  constructor
  · intro h
    exact congrArg LocalBytes.view (DataBlock.packed.inj h)
  · rintro rfl; rfl

def DataBlock.size : DataBlock → Nat
  | .packed b => b.length
  | .shared _ n => n

@[simp] theorem DataBlock.size_local (xs : Memory.Bytes) :
    (DataBlock.localBytes xs).size = xs.length := rfl

structure BufferSlots where
  data : Option DataBlock
  byteLength : Nat := 0
  byteLengthBlock : Option DataBlock := none
  maxByteLength : Option Nat := none
  detachKey : Option Value := none
  /-- Local blocks replaced during resize, retained for outstanding references. -/
  retired : List Memory.Bytes := []

def BufferSlots.isShared (b : BufferSlots) : Bool :=
  match b.data with | some (.shared ..) => true | _ => false

def BufferSlots.detached (b : BufferSlots) := b.data.isNone
def BufferSlots.fixed (b : BufferSlots) := b.maxByteLength.isNone
def BufferSlots.growable (b : BufferSlots) := b.isShared && b.byteLengthBlock.isSome

/-- Absent lengths denote the spec's auto length. -/
structure TypedArraySlots where
  buffer : ObjectId
  element : Buffer.Element
  byteOffset : Nat
  byteLength : Option Nat
  arrayLength : Option Nat

structure DataViewSlots where
  buffer : ObjectId
  byteOffset : Nat
  byteLength : Option Nat

end Runtime
end Ecma262

namespace Ecma262.Runtime
inductive AtomicMethod where
  | add | and | compareExchange | exchange | isLockFree | load | or | pause | store | sub | xor
  deriving DecidableEq

structure MemoryEntry where
  event : Memory.Event
  chosen : Memory.Bytes := []

def canonicalNaN : Buffer.Format.NaNChoice :=
  fun f _ => ⟨f.infinity + 1, by cases f <;> decide⟩

open Buffer
open Memory (Bytes)
def encodeLength (n : Nat) (little : Bool) : Bytes :=
  numericToRawBytes canonicalNaN 0 .u64 (.bigint n) little rfl

/-- Boundaries count operational events. A completed grow records the
particular write or read-modify-write inside that interval. A non-RangeError
throw also needs a possible in-bounds observation, but need not write. -/
structure GrowthCall where
  block : Nat
  requested : Nat
  start : Nat
  finish : Nat
  update : Option Nat

def GrowthCall.installs (block : Nat) (payload : Memory.Bytes) (m : MemoryEntry) : Prop :=
  (∃ tear, m.event = .write ⟨block,0,8⟩ .sc tear payload) ∨
  ∃ f, m.event = .rmw ⟨block,0,8⟩ payload f ∧ f m.chosen payload = payload

structure AgentSettings where
  littleEndian : Bool := true
  lockFree1 : Bool := true
  lockFree2 : Bool := true
  lockFree8 : Bool := true
  nan : Buffer.Format.NaNChoice := canonicalNaN
end Ecma262.Runtime
