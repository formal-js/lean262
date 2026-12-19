module

public import Ecma262.ValueDomain.DateAudit.Format.Grammar

@[expose] public section

namespace Ecma262.ValueDomain.DateAudit.Format
open Ecma262.Runtime Ecma262.Runtime.DateParse

theorem Year.prefix (y : Year xs f) (tail : Input) :
    DateParse.year (xs ++ tail) = some (f,tail) := by
  cases y with
  | @normal xs n h =>
    have p := h.prefix (by decide) tail
    cases xs with
    | nil => have := h.width;contradiction
    | cons x xs =>
      have := h.digit x (by simp)
      have sign : ¬ (x = 43 ∨ x = 45) := by omega
      simp only [DateParse.year,List.cons_append,ite_eq_right sign] at p ⊢
      rw [p]
      rfl
  | expanded sign h =>
    simp only [List.cons_append,DateParse.year,sign,ite_true,h.prefix (by decide)]
    rfl

theorem year_scanned (ok : DateParse.year xs = some (f,rest)) :
    ∃ ys, Year ys f ∧ xs = ys ++ rest := by
  cases xs with
  | nil => contradiction
  | cons c cs =>
    unfold DateParse.year at ok
    by_cases sign : c = 43 ∨ c = 45
    · simp only [sign,ite_true] at ok
      cases h : DateParse.digits 6 cs with
      | none => rw [h] at ok;contradiction
      | some pair =>
        obtain ⟨n,t⟩ := pair
        rw [h] at ok
        cases ok
        obtain ⟨ys,valid,rfl⟩ := scanned_digits h
        exact ⟨_,.expanded sign valid,rfl⟩
    simp only [ite_eq_right sign] at ok
    cases h : DateParse.digits 4 (c::cs) with
    | none => rw [h] at ok;contradiction
    | some pair =>
      obtain ⟨n,t⟩ := pair
      rw [h] at ok
      cases ok
      obtain ⟨ys,valid,eq⟩ := scanned_digits h
      exact ⟨_,.normal valid,eq⟩

theorem Calendar.prefix (cal : Calendar xs f) (tail : Input) (endDate : tail.head? ≠ some 45) :
    DateParse.calendar (xs ++ tail) = some (f,tail) := by
  cases cal with
  | year y =>
    rw [DateParse.calendar,y.prefix]
    cases tail with
    | nil => rfl
    | cons a rest =>
      have ne : a ≠ 45 := by simpa using endDate
      simp [ne]
  | month y m =>
    simp only [DateParse.calendar,List.append_assoc,List.cons_append,y.prefix,m.prefix (by decide),
      Option.bind_eq_bind,Option.bind_some]
    cases tail with
    | nil => rfl
    | cons a rest =>
      have ne : a ≠ 45 := by simpa using endDate
      simp [ne]
  | full y m d =>
    simp only [DateParse.calendar,List.append_assoc,List.cons_append,y.prefix,m.prefix (by decide),
      d.prefix (by decide),Option.bind_eq_bind,Option.bind_some]
    rfl

theorem calendar_scanned (ok : DateParse.calendar xs = some (f,rest)) :
    ∃ ds, Calendar ds f ∧ xs = ds ++ rest := by
  unfold DateParse.calendar at ok
  cases h : DateParse.year xs with
  | none => rw [h] at ok;contradiction
  | some pair =>
    obtain ⟨g,t⟩ := pair
    obtain ⟨ys,y,rfl⟩ := year_scanned h
    rw [h] at ok
    simp only [Option.bind_eq_bind,Option.bind_some] at ok
    split at ok
    next tail =>
      cases hm : DateParse.digits 2 tail with
      | none => rw [hm] at ok;contradiction
      | some pair =>
        obtain ⟨n,t⟩ := pair
        obtain ⟨ms,m,rfl⟩ := scanned_digits hm
        rw [hm] at ok
        simp only [Option.bind_some] at ok
        split at ok
        next tail =>
          cases hd : DateParse.digits 2 tail with
          | none => rw [hd] at ok;contradiction
          | some pair =>
            obtain ⟨l,u⟩ := pair
            obtain ⟨ds,d,rfl⟩ := scanned_digits hd
            rw [hd] at ok
            cases ok
            exact ⟨_,.full y m d,by simp⟩
        next =>
          cases ok
          exact ⟨_,.month y m,by simp⟩
    next =>
      cases ok
      exact ⟨_,.year y,rfl⟩

end Ecma262.ValueDomain.DateAudit.Format
