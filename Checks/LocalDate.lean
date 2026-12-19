import Ecma262.Runtime.LocalDate

namespace Checks.LocalDate
open Ecma262 Ecma262.Runtime Ecma262.Runtime.LocalDateFn
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 2200

theorem parts_agree (t : Date.Time) : parts t.val = DateFn.parts t := by
  unfold parts DateFn.parts
  rw [TimeZone.year_agrees,TimeZone.month_agrees,TimeZone.date_agrees]
  rfl

theorem fields_agree (t : Date.Time) (c : DateComponent) :
    DateFn.fieldValue (parts t.val) c = DateFn.fieldValue (DateFn.parts t) c := by
  rw [parts_agree]

theorem no_label (sys : TimeZone.System) (tv : Number) :
    timeZoneString sys tv none =
      offsetText (TimeZone.offsetMilliseconds (TimeZone.localOffsetNanoseconds sys tv)) := by
  simp [timeZoneString,zoneName]

theorem with_label (sys : TimeZone.System) (tv : Number) (name : JSString) :
    timeZoneString sys tv (some name) =
      timeZoneString sys tv none ++ [32,40] ++ name.val ++ [41] := by
  simp [timeZoneString, zoneName]

def nepalOffset : TimeZone.System :=
  .configured TimeZone.utcDatabase (lit "+05:45") (.inl (by decide +kernel))
def westOffset : TimeZone.System :=
  .configured TimeZone.utcDatabase (lit "-04:30") (.inl (by decide +kernel))

theorem east (n : Number) : timeZoneString nepalOffset n none = (lit "+0545").val := by
  rw [no_label]
  have h : TimeZone.localOffsetNanoseconds nepalOffset n = 20700000000000 := rfl
  rw [h]
  decide +kernel

theorem west (n : Number) : timeZoneString westOffset n none = (lit "-0430").val := by
  rw [no_label]
  have h : TimeZone.localOffsetNanoseconds westOffset n = -16200000000000 := rfl
  rw [h]
  decide +kernel

theorem east_minutes : getTimezoneOffset nepalOffset .zero = Number.ofInt (-345) := by decide +kernel

theorem west_minutes : getTimezoneOffset westOffset .zero = Number.ofInt 270 := by decide +kernel

theorem positive_edge :
    (TimeZone.localTime nepalOffset (Number.ofInt 8640000000000000)).intForBits >
      8640000000000000 := by decide +kernel

theorem negative_edge :
    (TimeZone.localTime westOffset (Number.ofInt (-8640000000000000))).intForBits <
      -8640000000000000 := by decide +kernel

theorem invalid_date (r : Realm) : toDateString r .nan = .done (lit "Invalid Date") := rfl

theorem invalid_still_converts (r : Realm) (o : ObjectId) (s : SymbolId) :
    LocalDateFn.set r o .nan .hours [.number .one,.number .zero,.number .zero,.symbol s] =
      .raise .typeError := rfl

theorem invalid_clock_no_write (r : Realm) (o : ObjectId) (n : Number) :
    LocalDateFn.set r o .nan .seconds [.number n] = .done (.number .nan) := rfl

theorem formatted_east : dateUnits nepalOffset .zero (some (lit "NPT")) =
    (lit "Thu Jan 01 1970 05:45:00 GMT+0545 (NPT)").val := by decide +kernel

theorem formatted_west : dateUnits westOffset .zero none =
    (lit "Wed Dec 31 1969 19:30:00 GMT-0430").val := by decide +kernel

theorem formatted_beyond_clip : dateUnits westOffset (Number.ofInt (-8640000000000000)) none =
    (lit "Mon Apr 19 -271821 19:30:00 GMT-0430").val := by decide +kernel

end Checks.LocalDate
