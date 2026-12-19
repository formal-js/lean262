import Ecma262.Runtime.DateMethods
namespace Checks.DateMethods
open Ecma262 Ecma262.Runtime Ecma262.Runtime.DateFn
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 2200

theorem date_range (t : Date.Time) : 1 ≤ Date.dateFromTime t ∧ Date.dateFromTime t ≤ 31 := by
  have bounds := Date.ordinal_bounds t
  unfold Date.dateFromTime Date.monthFromTime
  generalize Date.dayWithinYear t = d at *
  generalize Date.yearFromTime t = y at *
  cases leap : Date.isLeapYear y <;>
    simp only [leap,Bool.false_eq_true,↓reduceIte] at bounds ⊢ <;>
    repeat' split
  all_goals simp +decide [Date.monthStart,leap,show (3 : Fin 12).val = 3 from rfl,
    show (4 : Fin 12).val = 4 from rfl,
    show (5 : Fin 12).val = 5 from rfl,
    show (6 : Fin 12).val = 6 from rfl,
    show (7 : Fin 12).val = 7 from rfl,
    show (8 : Fin 12).val = 8 from rfl,
    show (9 : Fin 12).val = 9 from rfl,
    show (10 : Fin 12).val = 10 from rfl,
    show (11 : Fin 12).val = 11 from rfl] <;> omega

theorem digits_length (n w : Nat) (pos : 0 < w) (small : n < 10^w) :
    (digits decimal n).length ≤ w := by
  induction w generalizing n with
  | zero => omega
  | succ w ih =>
    rw [digits]
    change (if n < 10 then [_] else digits decimal (n/10) ++ [_]).length ≤ _
    split
    · simp
    · rw [Nat.pow_succ] at small
      have nonzero : 0 < w := by
        cases w with
        | zero => simp at small; omega
        | succ => omega
      have bound := ih (n / 10) nonzero (by omega)
      simp [bound]

theorem padded_length {n w : Nat} (pos : 0 < w) (small : n < 10^w) :
    (padded n w).length = w := by
  have bound := digits_length n w pos small
  simp [padded]
  omega


theorem iso_year_length (t : Date.Time) :
    (isoYear (Date.yearFromTime t)).length =
      if 0 ≤ Date.yearFromTime t ∧ Date.yearFromTime t ≤ 9999 then 4 else 7 := by
  have range := Ecma262.Date.year_range t
  unfold isoYear
  split
  · exact padded_length (by decide) (by omega)
  · rw [List.length_cons, padded_length (by decide) (by omega)]

theorem iso_length (t : Date.Time) :
    (isoUnits (parts t)).length =
      if 0 ≤ Date.yearFromTime t ∧ Date.yearFromTime t ≤ 9999 then 24 else 27 := by
  have two (n : Nat) (h : n < 100) : (padded n 2).length = 2 := padded_length (by decide) h
  have date := date_range t
  simp only [isoUnits,parts,timeFields,List.length_append,List.length_cons,List.length_nil]
  rw [iso_year_length, two _ (by omega), two _ (by omega), two _ (by unfold Date.hourFromTime; omega),
      two _ (by unfold Date.minuteFromTime; omega), two _ (by unfold Date.secondFromTime; omega),
      padded_length (by decide) (by unfold Date.millisecondFromTime; omega)]
  split <;> rfl

theorem invalid_iso : DateFn.toISOString .nan = .raise .rangeError := rfl

theorem invalid_utc : DateFn.toUTCString .nan = .done (.string (lit "Invalid Date")) := rfl

theorem missing_year (r : Realm) : dateUTC r [] = .done (.number .nan) := by rfl

theorem invalid_date_checks_conversions (r : Realm) (obj : ObjectId) (s : SymbolId) :
    DateFn.setUTC r obj .nan .minutes [.number .zero,.symbol s] = .raise .typeError := rfl

theorem invalid_date_no_write (r : Realm) (obj : ObjectId) (n : Number) :
    DateFn.setUTC r obj .nan .month [.number n] = .done (.number .nan) := rfl

theorem wrong_receiver (r : Realm) (args : List Value) :
    dateMethod r (.setUTC .fullYear) .null args = .raise .typeError := rfl

theorem reject_hint_object (o h : ObjectId) :
    DateFn.symbolToPrimitive (.object o) (.object h) = .raise .typeError := rfl

theorem default_as_string (o : ObjectId) :
    DateFn.symbolToPrimitive (.object o) (.string (lit "default")) =
      DateFn.symbolToPrimitive (.object o) (.string (lit "string")) := rfl

theorem writes_clipped_time (δ : Dispatch) (r : Realm) (h : Heap) (obj : ObjectId)
    (c : Cell) (old next : Number) (found : h.objects obj = some c) (valid : c.dateValue = some old) :
    Runs δ h (dateMethod r .setTime (.object obj) [.number next])
      (h.set obj {c with dateValue := some (Date.timeClip next)}) (.ok (.number (Date.timeClip next))) := by
  refine .step (.read found) ?_
  simp only [Program.bind,valid]
  exact .step (.read found) (.step (.write found) .done)

theorem epoch_iso : isoUnits (parts ⟨0,by decide⟩) =
    (lit "1970-01-01T00:00:00.000Z").val := by decide +kernel

theorem earliest_iso : isoUnits (parts ⟨-8640000000000000,by decide⟩) =
    (lit "-271821-04-20T00:00:00.000Z").val := by decide +kernel

theorem latest_iso : isoUnits (parts ⟨8640000000000000,by decide⟩) =
    (lit "+275760-09-13T00:00:00.000Z").val := by decide +kernel

theorem before_epoch : utcUnits (parts ⟨-1,by decide⟩) =
    (lit "Wed, 31 Dec 1969 23:59:59 GMT").val := by decide +kernel

theorem replace_leap_year :
    replaceField (parts ⟨951782400000,by decide⟩) .fullYear
      ⟨Number.ofInt 2001,none,none,none⟩ = Number.ofInt 983404800000 := by decide +kernel

end Checks.DateMethods
