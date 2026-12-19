module

public import Ecma262.ValueDomain.DateAudit.Roundtrip.English

@[expose] public section

namespace Ecma262.ValueDomain.DateAudit.Roundtrip
open Ecma262.Runtime Ecma262.Runtime.DateFn Date

def yearTime (p : Parts) (extra : Units) : Units :=
  yearFields p.year ++ [32] ++ timeString p ++ extra

theorem year_time (p : Parts) (extra : Units) :
    DateParse.displayYear ((yearTime p extra).map Fin.val) =
    some (p.year,clockText p (32 :: 71 :: 77 :: 84 :: extra.map Fin.val)) := by
  rw [yearTime,timeString,DateFn.timeFields]
  simp only [List.map_append,List.append_assoc,List.map_cons,List.cons_append,List.nil_append]
  exact read_displayYear _ _

def utcTail (p : Parts) : Units :=
  padded p.date.toNat 2 ++ [32] ++ monthName p.month ++ [32] ++ yearTime p []

theorem utc_form (p : Parts) :
    utcUnits p = weekdayName p.weekDay ++ [44,32] ++ utcTail p := by
  simp [utcUnits,utcTail,yearTime]

theorem utc_header (p : Parts) :
    (utcUnits p)[3]? = some 44 ∧ (utcUnits p).drop 5 = utcTail p := by
  rw [utc_form]
  constructor
  · rw [List.append_assoc,List.getElem?_append_right (by simp [week_length]),week_length]
    rfl
  exact List.drop_left' (by simp [week_length])

theorem utc_read {p : Parts} (bd : Bounded p) :
    DateParse.monthNumber (((utcTail p).drop 3).take 3) = some (p.month.val+1) ∧
    ∃ rem, DateParse.digits 2 ((utcTail p).map Fin.val) = some (p.date.toNat,rem) ∧
    (utcTail p).drop 7 = yearTime p [] := by
  have h := bd.1
  have hi : p.date.toNat < 10^2 := by omega
  have len := pad_length (by decide) hi
  rw [utcTail]
  constructor
  · rw [List.append_assoc _ [32] (yearTime p []),List.append_assoc,
        List.drop_left' (by simp [len]),List.take_left' (month_length _),month_read]
  refine ⟨([32] ++ monthName p.month ++ [32] ++ yearTime p []).map Fin.val,?_,List.drop_left' (by simp [len,month_length])⟩
  simp only [List.map_append,List.append_assoc]
  exact pad_read (by decide) hi _

theorem displayed_utc (r : Realm) {s : JSString} (t : Time)
    (whole : millisecondFromTime t = 0) (spell : s.val = utcUnits (parts t)) :
    DateParse.displayed r s = some (Number.ofInt t.val) := by
  obtain ⟨comma,txt⟩ := utc_header (parts t)
  obtain ⟨mon,rem,day,rest⟩ := utc_read (bounded t)
  simp only [DateParse.displayed,spell,comma,BEq.rfl,ite_true,txt,mon,
    List.drop_zero,day,rest,year_time,List.map_nil,Option.bind_eq_bind,Option.bind_some]
  have clock := clock_display (bounded t) [71,77,84]
  unfold dateFields at clock
  rw [clock]
  have wall := wall_second t whole
  unfold dateFields at wall
  simp only [Option.bind_some,wall,clipped,decode,guard,ite_true]
  rfl

theorem utc_roundtrip (r : Realm) {s : JSString} (t : Time)
    (whole : millisecondFromTime t = 0) (spell : s.val = utcUnits (parts t)) :
    DateParse.parse r s = Number.ofInt t.val := by
  have noISO : DateParse.readISO (s.val.map Fin.val) = none := by
    rw [spell,utc_form,List.append_assoc,english_iso]
  rw [DateParse.parse,noISO,displayed_utc r t whole spell]

theorem utc_length (t : Time) : (utcUnits (parts t)).length ≤ 32 := by
  have year := year_fields_length (year_small t)
  have len := time_length (bounded t)
  have hb := (bounded t).1
  have day := pad_length (by decide) (show (parts t).date.toNat < 10^2 by omega)
  simp only [utcUnits,timeString,List.length_append,week_length,month_length,len,day,
    List.length_cons,List.length_nil,show (literalUnits " GMT").length = 4 from rfl]
  omega

theorem utc_runs (δ : Dispatch) (h : Heap) (t : Time) :
    ∃ s : JSString, Runs δ h (toUTCString (Number.ofInt t.val)) h (.ok (.string s)) ∧
      s.val = utcUnits (parts t) := by
  have len := utc_length t
  have fits : (utcUnits (parts t)).length < 2^53 := by omega
  refine ⟨⟨_,fits⟩,?_,rfl⟩
  rw [toUTCString,not_nan,ite_eq_right (by decide),decode]
  exact .step .resolve (.step (.string fits) .done)

end Ecma262.ValueDomain.DateAudit.Roundtrip
