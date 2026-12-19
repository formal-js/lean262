import Ecma262.StringNumericAudit
import Checks.StringNumeric

namespace Checks.StringNumericAudit
open Ecma262 Grammar Grammar.StringNumeric NumericText Ecma262.StringNumericAudit

set_option maxRecDepth 8192
set_option exponentiation.threshold 2200
set_option maxHeartbeats 1400000

variable (cfg : RealmOptions)

theorem spaces (s : JSString) (white : Spaces (s.val.map Fin.val)) :
    toNumber cfg (.string s) = .done .zero ∧ toBigInt cfg (.string s) = .done 0 := by
  obtain ⟨_,number,_,integer⟩ := (Spelling.empty white).conversions (s := s) cfg
  exact ⟨number,integer⟩

theorem padded_minus :
    let s : JSString := ⟨[65279,10,45,48,48,48,8233,12288],by decide⟩
    toNumber cfg (.string s) = .done .negZero ∧ toBigInt cfg (.string s) = .done 0 := by
  intro s
  exact (negative_integer ..).mpr ⟨rfl,[65279,10],[48,48,48],[8233,12288],rfl,
    by simp [Spaces]; decide,by decide,by simp,by simp [Spaces]; decide⟩

theorem minus_small :
    let s : JSString := ⟨[45,49,101,45,51,50,52],by decide⟩
    toNumber cfg (.string s) = .done .negZero ∧ toBigInt cfg (.string s) = .raise .syntaxError := by
  intro s
  have m : Mantissa [49] [] false := ⟨by simp [DecimalMV.Valid],by simp [DecimalMV.Valid],
    fun _ => rfl,by decide⟩
  have e : Exponent [101,45,51,50,52] (-324) :=
    .present (.inr rfl) (.digits (ds := [51,50,52]) .minus (by simp [DecimalMV.Valid]) (by decide))
  have form : Spelling (s.val.map Fin.val) (finite .minus [49] [] (-324)) none :=
    .padded (l := []) (r := []) (by simp [Spaces]) (.decimal .minus m e) (by simp [Spaces])
  refine ⟨(negative_zero ..).mpr (.decimal (l := []) (r := [])
    (by simp [Spaces]) m e (by simp [Spaces]) ?_), (form.conversions cfg).2.2.2⟩
  change 2 * (1 * 10^0 * Number.scale) ≤ 10^324
  decide

theorem integer_looking (w : List Nat) (valid : DecimalMV.Valid w) (ne : w ≠ [])
    (s : JSString) (raw : s.val.map Fin.val = w ++ [46]) :
    Nonempty (RuntimeParse .StringNumericLiteral s) ∧
    toBigInt cfg (.string s) = .raise .syntaxError := by
  have m : Mantissa w [] true := ⟨valid,by simp [DecimalMV.Valid],by simp,by simpa⟩
  have p : Spelling (s.val.map Fin.val) (finite .absent w [] 0) none := by
    rw [raw]
    simpa [mantissa,Sign.write] using Spelling.padded (l := []) (r := []) (by simp [Spaces])
      (.decimal .absent m .absent) (by simp [Spaces])
  exact ⟨number_parse p,(p.conversions cfg).2.2.2⟩

theorem shared_hex :
    let n := root Checks.StringNumeric.hexNumber
    let i := root Checks.StringNumeric.hexInteger
    ∃ interpret, Trace .number n interpret (some 10) ∧ Trace .bigint i interpret (some 10) ∧
      n.text = i.text := by
  obtain ⟨_,_,nt,ns,sp,_⟩ := number_provenance Checks.StringNumeric.hexNumber
  obtain ⟨_,_,it,is,si,mv⟩ := integer_provenance Checks.StringNumeric.hexInteger
  have ten := Option.some.inj (mv.symm.trans (show stringIntegerMV _ = some 10 from rfl))
  obtain ⟨rfl,rfl⟩ := ns.unique is
  cases ten
  exact ⟨_,nt,it,sp.trans si.symm⟩

theorem infinity :
    let s := Checks.StringNumeric.infinity
    toNumber cfg (.string s) = .done (.inf false) ∧
    toBigInt cfg (.string s) = .raise .syntaxError := by
  have p : Spelling (Checks.StringNumeric.infinity.val.map Fin.val) (fun _ => .inf false) none :=
    .padded (l := []) (r := []) (by simp [Spaces]) (.infinity .plus) (by simp [Spaces])
  exact ⟨(p.conversions cfg).2.1,(p.conversions cfg).2.2.2⟩

theorem invalid (s : JSString) (bad : stringToNumber (fun _ _ => false) s = .nan) :
    toNumber cfg (.string s) = .done .nan ∧ toBigInt cfg (.string s) = .raise .syntaxError := by
  have no := (number_failure_iff ..).mp bad
  exact ⟨(number_failure ..).mpr no,(bigint_failure ..).mpr (fun ⟨p⟩ => no (number_of_integer p))⟩

example : ¬Nonempty (RuntimeParse .StringNumericLiteral ⟨[43,48,120,70],by decide⟩) :=
  (number_failure_iff (fun _ _ => false) _).mp (by decide)

example : ¬Nonempty (RuntimeParse .StringNumericLiteral ⟨[49,95,48],by decide⟩) :=
  (number_failure_iff (fun _ _ => false) _).mp (by decide)

example : ¬Nonempty (RuntimeParse .StringNumericLiteral ⟨[48,110],by decide⟩) :=
  (number_failure_iff (fun _ _ => false) _).mp (by decide)

example : ¬Nonempty (RuntimeParse .StringNumericLiteral ⟨[49,55296,56320],by decide⟩) :=
  (surrogate _ (d := 55296) (by decide) (by decide) (by decide)).1

end Checks.StringNumericAudit
