module

public import Ecma262.BytesProof.Bits

@[expose] public section

namespace Ecma262.Buffer
namespace Format
open Number

/-- Direct conversion of a binary64 input to the target format and back.
For finite inputs use the same sign, minimize distance over *all* target
ranks with ties to an even significand, then widen the selected value
exactly. The overflow comparison endpoint becomes a signed infinity. -/
def Conversion (f : Format) (input output : Number) : Prop :=
  match input with
  | .nan => output = .nan
  | .inf sign => output = .inf sign
  | .finite sign m =>
    ∃ r, f.Best (ticks m) r ∧
      ((r = f.infinity ∧ output = .inf sign) ∨
       (r < f.infinity ∧ ∃ target, ticks target = f.grid r ∧ output = .finite sign target))

theorem narrow_correct (f : Format) (x : Number) : f.Conversion x (f.narrow x) := by
  cases x with
  | nan | inf => rfl
  | finite neg m =>
    have best := f.rounded_best (ticks m)
    refine ⟨_,best,?_⟩
    change (_ ∧ f.decode (f.join neg (f.rounded (ticks m))) = _) ∨ (_ ∧ _)
    rcases Nat.eq_or_lt_of_le best.1 with atTop | finite
    · exact .inl ⟨atTop,by rw [atTop,f.decode_infinity]⟩
    · obtain ⟨a,eq,out⟩ := f.decode_finite neg finite
      exact .inr ⟨finite,a,eq,out⟩

theorem conversion_iff (f : Format) (input output : Number) :
    f.Conversion input output ↔ f.narrow input = output := by
  constructor
  · cases input with
    | nan | inf => exact fun h => Eq.symm h
    | finite neg m =>
      rintro ⟨r,hb,result⟩
      change f.decode (f.join neg (f.rounded (ticks m))) = _
      rw [(f.rounded_best (ticks m)).unique hb]
      rcases result with ⟨rfl,rfl⟩ | ⟨finite,target,eq,rfl⟩
      · exact f.decode_infinity _
      · obtain ⟨y,hy,out⟩ := f.decode_finite neg finite
        rw [out,Number.ticks_injective (hy.trans eq.symm)]
  · rintro rfl; exact f.narrow_correct _

theorem narrow_zero (f : Format) (neg : Bool) : f.narrow (.finite neg 0) = .finite neg 0 := by
  rw [← f.conversion_iff]
  have zero : ticks 0 = f.grid 0 := (f.grid_zero).symm
  exact ⟨0,by rw [zero]; exact f.best_grid (Nat.zero_le _),
    .inr ⟨f.infinity_pos,0,zero,rfl⟩⟩

theorem binary64_identity (x : Number) : binary64.narrow x = x := by
  cases x with
  | nan | inf => rfl
  | finite neg m =>
    rw [← binary64.conversion_iff]
    have finite : m.val < binary64.infinity := m.isLt
    exact ⟨m.val,by rw [← binary64_ticks]; exact binary64.best_grid (Nat.le_of_lt finite),
      .inr ⟨finite,m,(binary64_ticks m).symm,rfl⟩⟩

theorem binary64_bits (nan : NaNChoice) (id : Nat) (neg : Bool) (m : Magnitude) :
    binary64.encode nan id (.finite neg m) = (if neg then 2^63 else 0) + m.val := by
  change binary64.join neg (binary64.rounded (ticks m)) = _
  rw [← binary64_ticks,binary64.rounded_grid (Nat.le_of_lt m.isLt)]
  rfl

/-- The relationship between a ToNumber computation and the corresponding
Math function preserves every request and abrupt completion. Only normal
Number results are transformed. -/
inductive AfterToNumber (f : Format) : Eval Number → Eval Number → Prop where
  | done (converted : f.Conversion x y) : AfterToNumber f (.done x) (.done y)
  | raise : AfterToNumber f (.raise err) (.raise err)
  | get (rest : ∀ v, AfterToNumber f (p v) (q v)) :
      AfterToNumber f (.get obj key p) (.get obj key q)
  | callable (rest : ∀ b, AfterToNumber f (p b) (q b)) :
      AfterToNumber f (.callable obj p) (.callable obj q)
  | call (rest : ∀ v, AfterToNumber f (p v) (q v)) :
      AfterToNumber f (.call fn recv args p) (.call fn recv args q)
  | bigText {z : Int} {p q : { s : JSString // BigInt.ToString z decimal s } → Eval Number}
      (rest : ∀ s, AfterToNumber f (p s) (q s)) :
      AfterToNumber f (.bigText z p) (.bigText z q)
  | format {n : Number} {p q : { s : JSString // n.ToString decimal s } → Eval Number}
      (rest : ∀ s, AfterToNumber f (p s) (q s)) :
      AfterToNumber f (.format n p) (.format n q)

theorem after_to_number (f : Format) (e : Eval Number) :
    f.AfterToNumber e (Eval.bind e fun n => .done (f.narrow n)) := by
  induction e with
  | done x => exact .done (f.narrow_correct x)
  | raise => exact .raise
  | get _ _ _ ih => exact .get ih
  | callable _ _ ih => exact .callable ih
  | call _ _ _ _ ih => exact .call ih
  | bigText _ _ ih => exact .bigText ih
  | format _ _ ih => exact .format ih

end Format

theorem fround_correct (cfg : RealmOptions) (x : Value) :
    Format.binary32.AfterToNumber (toNumber cfg x) (fround cfg x) :=
  Format.binary32.after_to_number _

theorem f16round_correct (cfg : RealmOptions) (x : Value) :
    Format.binary16.AfterToNumber (toNumber cfg x) (f16round cfg x) :=
  Format.binary16.after_to_number _

end Ecma262.Buffer
