module

public import Ecma262.IndexProof.Numeral
public import Ecma262.Grammar.StringNumeric.SignedInteger
public import Ecma262.Grammar.StringNumeric.Normalization

@[expose] public section

namespace Ecma262.Index
open Number Number.Rendering Runtime.NumberFormat Grammar Grammar.StringNumeric NumericText

theorem digit_facts (i : Nat) (ds : Units) (h : Spells i ds) :
    DecimalMV.Valid (ds.map Fin.val) ∧ ds ≠ [] ∧
    DecimalMV.value (ds.map Fin.val) = i ∧
    ds.foldl (fun a u => a*10+(u.val-48)) 0 = i := by
  induction h with
  | digit lt =>
    simp [DecimalMV.Valid,DecimalMV.value]
    omega
  | @append q r ds pos lt _ ih =>
    obtain ⟨valid,ne,value,fold⟩ := ih
    simp only [List.map_append,List.map_cons,List.map_nil,List.foldl_append,fold,
      List.foldl_cons,List.foldl_nil,DecimalMV.append,value]
    refine ⟨?_,by simp,?_,?_⟩
    · intro c hc
      rcases List.mem_append.mp hc with old | last
      · exact valid c old
      · simp at last; omega
    · simp [DecimalMV.value]; omega
    · omega

theorem fold_digits (i : Nat) :
    (digits decimal i).foldl (fun a u => a*10+(u.val-48)) 0 = i :=
  (digit_facts _ _ (spells_digits i)).2.2.2

theorem digits_not_minus (i : Nat) : digits decimal i ≠ [45,48] := by
  intro eq
  have ok := (digit_facts _ _ (spells_digits i)).1
  rw [eq] at ok
  have bad := ok 45 (by decide)
  omega

theorem short_number (up : Choice) {ds : List Nat} (valid : DecimalMV.Valid ds)
    (ne : ds ≠ []) (small : ds.length ≤ 20) :
    decimalNumber up ds = some (ofInt (DecimalMV.value ds)) := by
  have spell : sign ds = (false,ds) := by
    cases ds with
    | nil => contradiction
    | cons d ds =>
      have := valid d (by simp)
      unfold NumericText.sign
      split <;> first | rfl | (simp_all only [List.cons.injEq]; omega)
  have h := decimal_scanner up (dot := false) (negative := false) (xs := ds) valid
    (f := []) (by simp [DecimalMV.Valid]) (fun _ => rfl) (by simpa)
    .absent (by simpa [mantissa] using spell)
  simp only [decimalParts,List.append_nil,List.length_nil,Int.ofNat_zero,Int.sub_zero,
    Bool.false_eq_true,ite_false] at h
  have bound : (DecimalMV.stripEnd (DecimalMV.skipZero ds)).length ≤ 20 := by
    have shorter (xs : List Nat) : (DecimalMV.skipZero xs).length ≤ xs.length := by
      have h := congrArg List.length (List.takeWhile_append_dropWhile
        (p := fun x : Nat => x == 48) (l := xs))
      rw [List.length_append] at h
      unfold DecimalMV.skipZero; omega
    unfold DecimalMV.stripEnd
    rw [List.length_reverse]
    exact Nat.le_trans (shorter _) (by rw [List.length_reverse]; exact Nat.le_trans (shorter _) small)
  rw [h,DecimalMV.round_short up _ valid bound]
  simp [DecimalMV.toNumber,ofInt]
  rw [show decide ((DecimalMV.value ds : Int) < 0) = false by simp]

theorem evaluated (up : Choice) (s : JSString) (xs : List Nat) (n : Number)
    (clean : trim s = xs) (ne : xs ≠ []) (base : nonDecimal xs = none)
    (value : decimalNumber up xs = some n) : stringToNumber up s = n := by
  rw [stringToNumber,clean]
  cases xs with
  | nil => contradiction
  | cons d ds => simp [base,value]

theorem scan_digits (up : Choice) {s : JSString} (text : s.val = digits decimal i)
    (bound : i < 2^53) : stringToNumber up s = ofInt i := by
  have facts := digit_facts i s.val ((spells_iff _ _).mpr text)
  have valid := facts.1
  have chars : DecimalChars (s.val.map Fin.val) := by
    intro c hc
    have := valid c hc
    omega
  have clean := trim_body s [] (s.val.map Fin.val) [] (by simp)
    (by simp) (by simp) chars.plain.clean
  have ne : s.val.map Fin.val ≠ [] := by simpa using facts.2.1
  have small : (s.val.map Fin.val).length ≤ 20 := by
    rw [List.length_map,text]
    exact digits_length_le decimal i 20 (by decide) (by change i < 10^20; omega)
  apply evaluated up s _ _ clean ne chars.no_base
  rw [short_number up valid ne small,facts.2.2.1]

end Ecma262.Index
