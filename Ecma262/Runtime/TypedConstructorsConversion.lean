module

public import Ecma262.Runtime.TypedConstructorsInstallation
public import Ecma262.BytesProof

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.TypedConstructors
open Buffer
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 2200

/-- Apply the conversion column of the TypedArray table to an already
numeric element. The floating rows have a blank conversion column and
use direct IEEE encoding at the target precision. -/
def operation (cfg : RealmOptions) (v : Value) : Element → Eval Numeric
  | .i8 => do return .number (← toInt8 cfg v)
  | .u8 => do return .number (← toUint8 cfg v)
  | .clamped => do return .number (← toUint8Clamp cfg v)
  | .i16 => do return .number (← toInt16 cfg v)
  | .u16 => do return .number (← toUint16 cfg v)
  | .i32 => do return .number (← toInt32 cfg v)
  | .u32 => do return .number (← toUint32 cfg v)
  | .i64 => do return .bigint (← toBigInt64 cfg v)
  | .u64 => do return .bigint (← toBigUint64 cfg v)
  | .float f => do return .number (f.narrow (← toNumber cfg v))

private theorem unsigned (w : Nat) (z : Int) (hw : 0 < w) :
    ((BitVec.ofInt w z).toNat : Int) = toFixedSizeInteger (.finite z) false w hw := by
  have pos : 0 < (2 : Nat)^w := Nat.pow_pos (by decide)
  rw [BitVec.toNat_ofInt,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  simp [toFixedSizeInteger]

private theorem signed (w : Nat) (z : Int) (hw : 0 < w) :
    (BitVec.ofNat w (BitVec.ofInt w z).toNat).toInt =
      toFixedSizeInteger (.finite z) true w hw := by
  have size : (2 : Int)^w = 2^(w-1) * 2 := by
    conv => lhs; rw [← Nat.sub_add_cancel hw,Int.pow_succ]
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.toInt_eq_toNat_cond]
  have cast := unsigned w z hw
  simp only [toFixedSizeInteger,Bool.false_eq_true,false_and,ite_false] at cast
  have c : ((2^w : Nat) : Int) = 2^w := by simp
  simp only [toFixedSizeInteger,true_and]
  split <;> split <;> omega

private theorem packed (n : Nat) (z : Int) (little : Bool) :
    unpack (endian little (endian little (pack (BitVec.ofInt (8*n) z).toNat n))) =
      (BitVec.ofInt (8*n) z).toNat :=
  decode_packed _ _ _ (by rw [show 256 = 2^8 by decide,← Nat.pow_mul]; exact BitVec.isLt _)

private theorem clamp (cfg : RealmOptions) (x : Number) :
    toUint8Clamp cfg (.number x) = .done (Number.ofInt (clamp8 x)) := by
  have zero : Number.ofInt 0 = .zero := by decide +kernel
  cases x with
  | nan => exact congrArg Eval.done zero.symm
  | inf s => cases s; exact rfl; exact congrArg Eval.done zero.symm
  | finite s m => cases s; exact rfl; exact congrArg Eval.done zero.symm

private theorem clamp_bound (x : Number) : clamp8 x < 256^1 := by
  cases x with
  | nan => decide
  | inf s => cases s <;> decide
  | finite s m => cases s <;> simp [clamp8]; omega

private theorem fixed (cfg : RealmOptions) (x : Number) (s : Bool) (w : Nat) (hw : 0 < w) :
    fixedNumber cfg s w hw (.number x) =
    .done (Number.ofInt (toFixedSizeInteger (.finite x.intForBits) s w hw)) := by
  cases x with
  | nan | finite => rfl
  | inf sign =>
    have value : toFixedSizeInteger (.finite 0) s w hw = 0 := by
      have pos : 0 < (2:Int)^(w-1) := Int.pow_pos (by decide)
      simp [toFixedSizeInteger,show ¬(0:Int) ≥ 2^(w-1) by omega]
    change Eval.done (Number.ofInt 0) = .done (Number.ofInt (toFixedSizeInteger (.finite 0) s w hw))
    rw [value]

theorem to_bytes (cfg : RealmOptions) (nan : Buffer.Format.NaNChoice) (id : Nat)
    (e : Element) (v : Numeric) (little : Bool) (ok : e.compatible v) :
    let bytes := numericToRawBytes nan id e v little ok
    operation cfg (typedValue v) e =
      .done (rawBytesToNumeric e bytes little (raw_size nan id e v little ok)) := by
  cases v with
  | bigint z =>
    cases e <;> try contradiction
    case i64 =>
      simp only [rawBytesToNumeric,numericToRawBytes,Element.size,Element.big,Element.unsigned,
        Bool.false_eq_true,ite_true,ite_false]
      rw [show 64 = 8*8 by decide,packed,signed _ _ (by decide)]
      rfl
    case u64 =>
      simp only [rawBytesToNumeric,numericToRawBytes,Element.size,Element.big,Element.unsigned,
        ite_true]
      rw [show 64 = 8*8 by decide,packed,unsigned _ _ (by decide)]
      rfl
  | number x =>
    cases e
    case i64 | u64 => cases ok
    case float f =>
      dsimp only
      rw [float_write_read]
      rfl
    case clamped =>
      simp only [operation,typedValue,clamp,rawBytesToNumeric,numericToRawBytes,Element.size,
        Element.big,Element.unsigned,ite_true,Bool.false_eq_true,ite_false]
      rw [decode_packed _ _ _ (clamp_bound x)]
      rfl
    all_goals
      simp only [operation,typedValue,toInt8,toUint8,toInt16,toUint16,toInt32,toUint32,
        fixed,rawBytesToNumeric,numericToRawBytes,Element.size,Element.big,Element.unsigned,
        Bool.false_eq_true,ite_true,ite_false,packed]
      first | rw [signed _ _ (by decide)] | rw [unsigned _ _ (by decide)]
      rfl

end Ecma262.Runtime.TypedConstructors
