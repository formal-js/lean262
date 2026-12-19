module

public import Ecma262.Conversion
public import Ecma262.Memory

@[expose] public section

namespace Ecma262
open Memory
namespace Buffer

inductive Format where | binary16 | binary32 | binary64
  deriving DecidableEq
namespace Format
def fractionBits : Format → Nat | .binary16 => 10 | .binary32 => 23 | .binary64 => 52
def maxExponent : Format → Nat | .binary16 => 31 | .binary32 => 255 | .binary64 => 2047
/-- Difference between the minimum subnormal exponent and -1074. -/
def shift : Format → Nat | .binary16 => 1050 | .binary32 => 925 | .binary64 => 0
def infinity (f : Format) := f.maxExponent * 2^f.fractionBits
def signBit (f : Format) := (f.maxExponent+1) * 2^f.fractionBits

def decode (f : Format) (bits : Nat) : Number :=
  let sign := decide (bits ≥ f.signBit)
  let rank := bits % f.signBit
  let e := rank / 2^f.fractionBits
  let fraction := rank % 2^f.fractionBits
  if e = f.maxExponent then
    if fraction = 0 then .inf sign else .nan
  else
    let significand := if e = 0 then fraction else 2^f.fractionBits + fraction
    Number.roundTicks sign (significand * 2^(f.shift + (e-1))) 1 (by decide)

/-- A fixed choice of NaN encoding for each format and each
implementation-distinguishable NaN identity. -/
abbrev NaNChoice := (f : Format) → Nat → { b : Nat // b < 2*f.signBit ∧ f.infinity < b % f.signBit }

def encode (f : Format) (nan : NaNChoice) (identity : Nat) (x : Number) : Nat :=
  match x with
  | .nan => (nan f identity).val
  | .inf s => (if s then f.signBit else 0) + f.infinity
  | .finite s m =>
    let n := Number.ticks m
    let k := n.log2 - (f.fractionBits + f.shift)
    let rank := k * 2^f.fractionBits + Number.roundEven n (2^(f.shift + k))
    (if s then f.signBit else 0) + min rank f.infinity

def narrow (f : Format) (x : Number) : Number :=
  match x with
  | .finite s m =>
    let n := Number.ticks m
    let k := n.log2 - (f.fractionBits + f.shift)
    let rank := k * 2^f.fractionBits + Number.roundEven n (2^(f.shift + k))
    f.decode ((if s then f.signBit else 0) + min rank f.infinity)
  | _ => x
end Format

def fround (cfg : RealmOptions) (x : Value) : Eval Number := do
  return Format.binary32.narrow (← toNumber cfg x)
def f16round (cfg : RealmOptions) (x : Value) : Eval Number := do
  return Format.binary16.narrow (← toNumber cfg x)

inductive Element where
  | i8 | u8 | clamped | i16 | u16 | i32 | u32 | i64 | u64 | float (f : Format)
  deriving DecidableEq
namespace Element
def size : Element → Nat
  | .i8 | .u8 | .clamped => 1
  | .i16 | .u16 | .float .binary16 => 2
  | .i32 | .u32 | .float .binary32 => 4
  | .i64 | .u64 | .float .binary64 => 8
def unsigned : Element → Bool
  | .u8 | .u16 | .u32 | .u64 | .clamped => true
  | _ => false
def unclampedInteger : Element → Bool
  | .i8 | .u8 | .i16 | .u16 | .i32 | .u32 => true
  | _ => false
def big : Element → Bool | .i64 | .u64 => true | _ => false
def noTear (t : Element) (sc : Bool) := t.unclampedInteger || (t.big && sc)

def compatible (t : Element) : Numeric → Prop
  | .bigint _ => t.big = true
  | .number _ => t.big = false
end Element

def unpack : Bytes → Nat
  | [] => 0
  | b :: bs => b.val + 256 * unpack bs

def pack (n : Nat) : Nat → Bytes
  | 0 => []
  | k+1 => ⟨n % 256, Nat.mod_lt _ (by decide)⟩ :: pack (n / 256) k

theorem pack_size (n k : Nat) : (pack n k).length = k := by
  induction k generalizing n <;> simp_all [pack]

theorem pack_unpack (bs : Bytes) : pack (unpack bs) bs.length = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, unpack, pack, List.cons.injEq, Fin.ext_iff]
    exact ⟨by omega, by rw [show (b.val + 256 * unpack bs) / 256 = unpack bs by omega, ih]⟩

def endian (little : Bool) (bs : Bytes) := if little then bs else bs.reverse

def rawBytesToNumeric (t : Element) (bs : Bytes) (little : Bool) (_ : bs.length = t.size) :
    Numeric :=
  let n := unpack (endian little bs)
  match t with
  | .float f => .number (f.decode n)
  | _ =>
    let z := if t.unsigned then (n : Int) else (BitVec.ofNat (8*t.size) n).toInt
    if t.big then .bigint z else .number (Number.ofInt z)

def clamp8 : Number → Nat
  | .inf false => 255
  | .finite false m => min 255 (Number.roundEven (Number.ticks m) Number.scale)
  | _ => 0

def numericToRawBytes (nan : Format.NaNChoice) (identity : Nat)
    (t : Element) (v : Numeric) (little : Bool) (_ : t.compatible v) : Bytes :=
  let n := match v with
    | .bigint z => (BitVec.ofInt 64 z).toNat
    | .number x =>
      match t with
      | .float f => f.encode nan identity x
      | .clamped => clamp8 x
      | _ => (BitVec.ofInt (8*t.size) x.intForBits).toNat
  endian little (pack n t.size)

theorem raw_size (nan : Format.NaNChoice) (tag : Nat) (t : Element) (v : Numeric)
    (little : Bool) (h : t.compatible v) :
    (numericToRawBytes nan tag t v little h).length = t.size := by
  cases little <;> simp [numericToRawBytes,endian,pack_size]

def byteListBitwiseOp (op : BitOp) (x y : Bytes) (_ : x.length = y.length) : Bytes :=
  List.zipWith (fun a b =>
    let l := BitVec.ofNat 8 a.val
    let r := BitVec.ofNat 8 b.val
    match op with
    | .and => (l &&& r).toFin
    | .or => (l ||| r).toFin
    | .xor => (l ^^^ r).toFin) x y

def byteListEqual (x y : Bytes) := decide (x = y)

end Buffer
theorem Buffer.Element.size_pos (e : Buffer.Element) : 0 < e.size := by
  cases e with
  | float f => cases f <;> decide
  | _ => decide

end Ecma262
