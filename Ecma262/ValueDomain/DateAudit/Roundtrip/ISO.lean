module

public import Ecma262.ValueDomain.DateAudit.Roundtrip.Fields

@[expose] public section

namespace Ecma262.ValueDomain.DateAudit.Roundtrip
open Ecma262.Runtime Ecma262.Runtime.DateFn Date

def dayText (p : Parts) (tail : List Nat) :=
  (isoYear p.year).map Fin.val ++
    (45 :: (pad (p.month.val+1) 2 ++ (45 :: (pad p.date.toNat 2 ++ tail))))

def clockText (p : Parts) (tail : List Nat) :=
  pad p.hour.toNat 2 ++ (58 :: (pad p.minute.toNat 2 ++
    (58 :: (pad p.second.toNat 2 ++ tail))))

def nanoText (p : Parts) := 46 :: (pad p.millisecond.toNat 3 ++ [90])

theorem calendar_read {p : Parts} (small : p.year.natAbs < 1000000) (bd : Bounded p)
    (rest : List Nat) : DateParse.calendar (dayText p rest) = some (dateFields p,rest) := by
  obtain ⟨date,_⟩ := bd
  simp only [dayText,DateParse.calendar,year_read small,Option.bind_eq_bind,Option.bind_some,
    pad_read (by decide) (show p.month.val+1 < 10^2 by omega),
    pad_read (by decide) (show p.date.toNat < 10^2 by omega)]
  rfl

theorem clock_iso {p : Parts} (bd : Bounded p) :
    DateParse.clock (dateFields p) (clockText p (nanoText p)) =
      some ({millisFields p with offset := none},[90]) := by
  obtain ⟨_,hh,hm,hs,hms⟩ := bd
  simp only [clockText,nanoText,DateParse.clock,Option.bind_eq_bind,Option.bind_some,
    pad_read (by decide) (show p.hour.toNat < 10^2 by omega),
    pad_read (by decide) (show p.minute.toNat < 10^2 by omega),
    pad_read (by decide) (show p.second.toNat < 10^2 by omega),
    pad_read (by decide) (show p.millisecond.toNat < 10^3 by omega)]
  rfl

theorem clock_display {p : Parts} (bd : Bounded p) (rest : List Nat) :
    DateParse.clock (dateFields p) (clockText p (32 :: rest)) =
      some (timeFields (dateFields p) p,32 :: rest) := by
  obtain ⟨_,hh,hm,hs,_⟩ := bd
  simp only [clockText,DateParse.clock,Option.bind_eq_bind,Option.bind_some,
    pad_read (by decide) (show p.hour.toNat < 10^2 by omega),
    pad_read (by decide) (show p.minute.toNat < 10^2 by omega),
    pad_read (by decide) (show p.second.toNat < 10^2 by omega)]
  rfl

theorem year_small (t : Time) : (parts t).year.natAbs < 1000000 := by
  have := year_bounds t
  simp only [parts]
  omega

theorem iso_text (p : Parts) :
    (isoUnits p).map Fin.val = dayText p (84 :: clockText p (nanoText p)) := by
  simp only [isoUnits,DateFn.timeFields,List.map_append,List.map_cons,List.map_nil,
    List.append_assoc,List.cons_append,List.nil_append]
  rfl

theorem parse_iso (t : Time) :
    DateParse.readISO ((isoUnits (parts t)).map Fin.val) = some (millisFields (parts t)) := by
  rw [iso_text,DateParse.readISO,calendar_read (year_small t) (bounded t)]
  simp only [Option.bind_eq_bind,Option.bind_some,List.isEmpty_cons,Bool.false_eq_true,
    ite_false,clock_iso (bounded t)]
  rfl

theorem iso_roundtrip (r : Realm) {s : JSString} (t : Time)
    (spelling : s.val = isoUnits (parts t)) :
    DateParse.parse r s = Number.ofInt t.val := by
  rw [DateParse.parse,spelling,parse_iso]
  simp only [DateParse.Fields.resolve,wall_read]
  change DateParse.clipped (t.val - 0) = _
  rw [Int.sub_zero,clipped]

theorem time_length {p : Parts} (bd : Bounded p) : (DateFn.timeFields p).length = 8 := by
  obtain ⟨_,hh,hm,hs,_⟩ := bd
  simp [DateFn.timeFields,pad_length (by decide) (show p.hour.toNat < 10^2 by omega),
    pad_length (by decide) (show p.minute.toNat < 10^2 by omega),
    pad_length (by decide) (show p.second.toNat < 10^2 by omega)]

theorem iso_length (t : Time) :
    let len := (isoUnits (parts t)).length
    len = 24 ∨ len = 27 := by
  let p := parts t
  have bd := bounded t
  have yr := year_small t
  change (isoUnits p).length = 24 ∨ (isoUnits p).length = 27
  change Bounded p at bd
  change p.year.natAbs < 1000000 at yr
  have clock := time_length bd
  obtain ⟨date,_,_,_,ms⟩ := bd
  simp [isoUnits,clock,pad_length (by decide) (show p.month.val+1 < 10^2 by omega),
    pad_length (by decide) (show p.date.toNat < 10^2 by omega),
    pad_length (by decide) (show p.millisecond.toNat < 10^3 by omega)]
  rw [isoYear]
  split
  · left; rw [pad_length (by decide) (by omega)]
  right
  rw [List.length_cons,pad_length (by decide) yr]

theorem iso_runs (δ : Dispatch) (h : Heap) (t : Time) :
    ∃ s : JSString, Runs δ h (toISOString (Number.ofInt t.val)) h (.ok (.string s)) ∧
      s.val = isoUnits (parts t) := by
  have small := year_small t
  have len := iso_length t
  have fits : (isoUnits (parts t)).length < 2^53 := by omega
  refine ⟨⟨_,fits⟩,?_,rfl⟩
  rw [toISOString,not_nan,ite_eq_right (by decide),decode]
  apply Runs.step Executes.resolve
  have no : ¬ (parts t).year.natAbs > 999999 := by omega
  simp only [Program.bind,no,ite_false]
  exact .step (.string fits) .done

end Ecma262.ValueDomain.DateAudit.Roundtrip
