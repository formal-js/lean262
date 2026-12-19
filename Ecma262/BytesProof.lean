module

public import Ecma262.BytesProof.Boundaries

@[expose] public section

namespace Ecma262.Buffer
open Number

/-- The exact integer encoded by a floating element's bytes. Finite
values use the globally nearest target magnitude, with the original
sign. NaN identity is supplied by the implementation. -/
def Format.Encoding (f : Format) (nan : Format.NaNChoice) (id : Nat)
    (x : Number) (word : Nat) : Prop :=
  match x with
  | .nan => word = (nan f id).val
  | .inf neg => word = f.join neg f.infinity
  | .finite neg m => ∃ r, f.Best (ticks m) r ∧ word = f.join neg r

theorem Format.encoding_iff (f : Format) (nan : Format.NaNChoice) (id : Nat)
    (x : Number) (word : Nat) : f.Encoding nan id x word ↔ word = f.encode nan id x := by
  cases x with
  | nan | inf => rfl
  | finite neg m =>
    constructor
    · rintro ⟨r,h,rfl⟩
      exact congrArg (f.join neg) (h.unique (f.rounded_best _))
    · rintro rfl
      exact ⟨_,f.rounded_best _,rfl⟩

theorem float_bytes_correct (nan : Format.NaNChoice) (id : Nat) (f : Format) (x : Number)
    (little : Bool) :
    let raw := numericToRawBytes nan id (.float f) (.number x) little (float_compatible f x)
    f.Encoding nan id x (unpack (endian little raw)) ∧
      ∃ y, rawBytesToNumeric (.float f) raw little (raw_size nan id _ _ little _) = .number y ∧
        f.Conversion x y :=
  ⟨(f.encoding_iff _ _ _ _).mpr (float_encoding nan id f x little),
    _,float_write_read nan id f x little,f.narrow_correct x⟩

theorem fround_iff (cfg : RealmOptions) (x y : Number) :
    fround cfg (.number x) = .done y ↔ Format.binary32.Conversion x y := by
  rw [Format.conversion_iff]
  exact iff_of_eq (Eval.done.injEq _ _)

theorem f16round_iff (cfg : RealmOptions) (x y : Number) :
    f16round cfg (.number x) = .done y ↔ Format.binary16.Conversion x y := by
  rw [Format.conversion_iff]
  exact iff_of_eq (Eval.done.injEq _ _)

end Ecma262.Buffer
