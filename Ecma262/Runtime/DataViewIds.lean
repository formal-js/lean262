module

public import Ecma262.Runtime.BinaryTypes

@[expose] public section

namespace Ecma262.Runtime

/-- DataView has no Uint8Clamped accessors. -/
inductive ViewElement where
  | i64 | u64 | f16 | f32 | f64 | i8 | i16 | i32 | u8 | u16 | u32
  deriving DecidableEq, Repr

def ViewElement.type : ViewElement → Buffer.Element
  | .i64 => .i64
  | .u64 => .u64
  | .f16 => .float .binary16
  | .f32 => .float .binary32
  | .f64 => .float .binary64
  | .i8 => .i8
  | .i16 => .i16
  | .i32 => .i32
  | .u8 => .u8
  | .u16 => .u16
  | .u32 => .u32

def ViewElement.all : List ViewElement :=
  [.i64,.u64,.f16,.f32,.f64,.i8,.i16,.i32,.u8,.u16,.u32]

inductive DataViewMethod where
  | buffer | byteLength | byteOffset
  | get (kind : ViewElement) | set (kind : ViewElement)
  deriving DecidableEq, Repr

def DataViewMethod.getters : List DataViewMethod := [.buffer,.byteLength,.byteOffset]

def DataViewMethod.methods : List DataViewMethod :=
  ViewElement.all.map .get ++ ViewElement.all.map .set

def DataViewMethod.arity : DataViewMethod → Nat
  | .get _ => 1
  | .set _ => 2
  | _ => 0

inductive Uint8Method where
  | fromBase64 | fromHex | setFromBase64 | setFromHex | toBase64 | toHex
  deriving DecidableEq, Repr

def Uint8Method.staticMethods : List Uint8Method := [.fromBase64,.fromHex]

def Uint8Method.methods : List Uint8Method := [.setFromBase64,.setFromHex,.toBase64,.toHex]

def Uint8Method.arity : Uint8Method → Nat
  | .toBase64 | .toHex => 0
  | _ => 1

end Ecma262.Runtime
