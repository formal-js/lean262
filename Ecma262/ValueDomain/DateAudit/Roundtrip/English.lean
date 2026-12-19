module

public import Ecma262.ValueDomain.DateAudit.Roundtrip.ISO

@[expose] public section

namespace Ecma262.ValueDomain.DateAudit.Roundtrip
open Grammar Grammar.StringNumeric Ecma262.Runtime Ecma262.Runtime.DateFn Date

theorem month_read : ∀ m : Fin 12, DateParse.monthNumber (monthName m) = some (m.val+1) := by
  decide +kernel

theorem month_length : ∀ m : Fin 12, (monthName m).length = 3 := by decide +kernel

theorem week_length : ∀ w : Fin 7, (weekdayName w).length = 3 := by decide +kernel

theorem week_initial : ∀ w : Fin 7, 57 < ((weekdayName w)[0]?.getD 0).val := by decide +kernel

theorem weekday_year (w : Fin 7) (tail : Units) :
    DateParse.year ((weekdayName w ++ tail).map Fin.val) = none := by
  have lt := week_initial w
  have len := week_length w
  generalize weekdayName w = xs at *
  cases xs with
  | nil => contradiction
  | cons u us =>
    change 57 < u.val at lt
    let rest := (us ++ tail).map Fin.val
    have bad : NumericText.readDigits decimal ((u.val :: rest).take 4) = none := by
      cases eq : NumericText.readDigits decimal ((u.val :: rest).take 4) with
      | none => rfl
      | some n =>
        have h := ((read_iff ..).mp ⟨n,eq⟩).2 u.val (by simp)
        have := (decimal_test _).mp h
        omega
    change DateParse.year (u.val :: rest) = _
    have nonSign : ¬ (u.val = 43 ∨ u.val = 45) := by omega
    simp only [DateParse.year,ite_eq_right nonSign,DateParse.digits,bad,guard]
    split <;> rfl

theorem english_iso (w : Fin 7) (tail : Units) :
    DateParse.readISO ((weekdayName w ++ tail).map Fin.val) = none := by
  rw [DateParse.readISO,DateParse.calendar,weekday_year]
  rfl

theorem year_digits (y : Int) :
    4 ≤ (pad y.natAbs 4).length ∧ ((pad y.natAbs 4).head? ≠ some 45) := by
  constructor
  · simp only [pad,List.length_map,padded,List.length_append,List.length_replicate]
    omega
  intro bad
  have h := (pad_facts y.natAbs 4).1 45 (List.mem_of_mem_head? (by simp [bad]))
  omega

def year_body (negative : Bool) (ys : List Nat) : Option (Int × List Nat) := do
  let ds := ys.takeWhile (· != 32)
  guard (4 ≤ ds.length)
  let y ← NumericText.readDigits decimal ds
  let 32 :: tail := ys.drop ds.length | none
  return (Number.signed negative y,tail)

theorem read_displayYear (y : Int) (rest : List Nat) :
    DateParse.displayYear ((yearFields y).map Fin.val ++ 32 :: rest) = some (y,rest) := by
  have e : DateParse.displayYear ((yearFields y).map Fin.val ++ 32 :: rest) =
      year_body (decide (y < 0)) (pad y.natAbs 4 ++ 32 :: rest) := by
    rw [yearFields]
    by_cases neg : y < 0
    · rw [ite_eq_left neg,decide_eq_true neg];rfl
    rw [ite_eq_right neg,decide_eq_false neg]
    change DateParse.displayYear (pad y.natAbs 4 ++ 32 :: rest) = _
    have := (year_digits y).2
    generalize pad y.natAbs 4 = ds at *
    cases ds with
    | nil => rfl
    | cons d ds =>
      have h : d ≠ 45 := by simpa using this
      simp [DateParse.displayYear,h,year_body];rfl
  obtain ⟨valid,ne,value⟩ := pad_facts y.natAbs 4
  have clean : ∀ c ∈ pad y.natAbs 4, (c != 32) = true := by
    intro c hc;have := valid c hc;simp;omega
  rw [e,year_body]
  simp only [List.takeWhile_append_of_pos clean,show (32 :: rest).takeWhile (· != 32) = [] by rfl,
    List.append_nil,guard,(year_digits y).1,ite_true,read_decimal _ valid ne,value,
    List.drop_left,Option.bind_eq_bind,Option.bind_some,Number.signed,decide_eq_true_eq]
  split <;> simp <;> omega

theorem year_fields_length {y : Int} (small : y.natAbs < 1000000) :
    (yearFields y).length ≤ 7 := by
  have h := Number.Rendering.digits_length_le decimal y.natAbs 6 (by decide) small
  simp only [yearFields,padded,List.length_append,List.length_replicate]
  split <;> simp <;> omega

end Ecma262.ValueDomain.DateAudit.Roundtrip
