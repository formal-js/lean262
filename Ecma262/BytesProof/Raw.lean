module

public import Ecma262.BytesProof.Conversion

@[expose] public section

namespace Ecma262.Buffer
open Memory

theorem unpack_pack (n k : Nat) : unpack (pack n k) = n % 256^k := by
  induction k generalizing n with
  | zero => simp [unpack,pack,Nat.mod_one]
  | succ k ih =>
    rw [pack,unpack,ih,Nat.pow_succ,Nat.mul_comm _ 256,Nat.mod_mul]

theorem unpack_bound (bs : Bytes) : unpack bs < 256^bs.length := by
  have h := Nat.mod_lt (unpack bs) (Nat.pow_pos (by decide : 0 < 256) (n:=bs.length))
  rwa [← unpack_pack,pack_unpack] at h

theorem endian_length (little : Bool) (bs : Bytes) : (endian little bs).length = bs.length := by
  cases little <;> simp [endian]

theorem endian_endian (little : Bool) (bs : Bytes) : endian little (endian little bs) = bs := by
  cases little <;> simp [endian]

theorem decode_packed (little : Bool) (n k : Nat) (fits : n < 256^k) :
    unpack (endian little (endian little (pack n k))) = n := by
  rw [endian_endian,unpack_pack,Nat.mod_eq_of_lt fits]

theorem encode_unpacked (little : Bool) (bs : Bytes) (size : bs.length = k) :
    endian little (pack (unpack (endian little bs)) k) = bs := by
  rw [← size,← endian_length little bs,pack_unpack,endian_endian]

theorem float_range (f : Format) : 256^(Element.float f).size = 2*f.signBit := by
  cases f <;> decide

theorem float_unpacked (f : Format) (little : Bool) (size : List.length bs = (Element.float f).size) :
    unpack (endian little bs) < 2*f.signBit := by
  have h := unpack_bound (endian little bs)
  rwa [endian_length,size,float_range] at h

theorem float_compatible (f : Format) (x : Number) : (Element.float f).compatible (.number x) := rfl

theorem float_encoding (nan : Format.NaNChoice) (id : Nat) (f : Format) (x : Number)
    (little : Bool) :
    unpack (endian little (numericToRawBytes nan id (.float f) (.number x) little
      (float_compatible f x))) = f.encode nan id x :=
  decode_packed little _ _ (by rw [float_range]; exact f.encode_bound nan id x)

/-- NumericToRawBytes followed by RawBytesToNumeric in either byte order.
All rounding is exactly the direct conversion, even for binary16. -/
theorem float_write_read (nan : Format.NaNChoice) (id : Nat) (f : Format) (x : Number)
    (little : Bool) :
    rawBytesToNumeric (.float f)
      (numericToRawBytes nan id (.float f) (.number x) little (float_compatible f x)) little
      (raw_size nan id _ _ little _) = .number (f.narrow x) := by
  simp only [rawBytesToNumeric,float_encoding,f.decode_encode]

theorem binary64_write_read (nan : Format.NaNChoice) (id : Nat) (x : Number) (little : Bool) :
    rawBytesToNumeric (.float .binary64)
      (numericToRawBytes nan id (.float .binary64) (.number x) little (float_compatible _ _)) little
      (raw_size nan id _ _ little _) = .number x := by
  rw [float_write_read,Format.binary64_identity]

theorem float_input_compatible (f : Format) (bs : Bytes) (little : Bool)
    (size : bs.length = (Element.float f).size) :
    (Element.float f).compatible (rawBytesToNumeric (.float f) bs little size) := rfl

/-- RawBytesToNumeric followed by NumericToRawBytes preserves every
bit except for NaN payload selection, which is fixed by nan and id. -/
theorem float_read_write (nan : Format.NaNChoice) (id : Nat) (f : Format) (bs : Bytes)
    (little : Bool) (size : bs.length = (Element.float f).size) :
    numericToRawBytes nan id (.float f) (rawBytesToNumeric (.float f) bs little size)
      little (float_input_compatible f bs little size) =
        if f.infinity < unpack (endian little bs) % f.signBit then
          endian little (pack (nan f id).val (Element.float f).size) else bs := by
  simp only [rawBytesToNumeric,numericToRawBytes,
    f.encode_decode nan id (float_unpacked f little size)]
  split
  · rfl
  · exact encode_unpacked little bs size

end Ecma262.Buffer
