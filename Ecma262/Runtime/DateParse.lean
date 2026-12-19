module

public import Ecma262.Runtime.LocalDate

@[expose] public section

namespace Ecma262.Runtime
namespace DateParse

abbrev Input := List Nat

def digits (width : Nat) (src : Input) : Option (Nat × Input) := do
  let ds := src.take width
  guard (ds.length = width)
  return (← NumericText.readDigits decimal ds,src.drop width)

structure Fields where
  year : Int
  month : Nat := 1
  day : Nat := 1
  hour : Nat := 0
  minute : Nat := 0
  second : Nat := 0
  ms : Nat := 0
  offset : Option Int := some 0
  validYear : Bool := true
  validOffset : Bool := true
  deriving DecidableEq

def year (src : Input) : Option (Fields × Input) := do
  match src with
  | sign :: rest =>
    if sign = 43 ∨ sign = 45 then
      let (y,remaining) ← digits 6 rest
      return ({year := Number.signed (sign == 45) y,validYear := sign != 45 || y != 0},remaining)
  | [] => return ← none
  let (y,rest) ← digits 4 src
  return ({year := y},rest)

def calendar (src : Input) : Option (Fields × Input) := do
  let (f,tail) ← year src
  let 45 :: m := tail | return (f,tail)
  let (month,tail) ← digits 2 m
  let f := {f with month}
  let 45 :: d := tail | return (f,tail)
  let (day,tail) ← digits 2 d
  return ({f with day},tail)

def clock (f : Fields) (src : Input) : Option (Fields × Input) := do
  let (hour,58 :: m) ← digits 2 src | none
  let (minute,tail) ← digits 2 m
  let f := {f with hour,minute,offset := none}
  let 58 :: sec := tail | return (f,tail)
  let (second,tail) ← digits 2 sec
  let f := {f with second}
  let 46 :: frac := tail | return (f,tail)
  let (ms,tail) ← digits 3 frac
  return ({f with ms},tail)

def zone (f : Fields) : Input → Option Fields
  | [] => some f
  | [90] => some {f with offset := some 0}
  | [sign,a,b,58,c,d] => do
    guard (sign = 43 ∨ sign = 45)
    let hh ← NumericText.readDigits decimal [a,b]
    let mm ← NumericText.readDigits decimal [c,d]
    let delta := Number.signed (sign == 45) ((hh*60+mm)*60000)
    return {f with offset := some delta,validOffset := hh < 24 && mm < 60}
  | _ => none

def readISO (src : Input) : Option Fields := do
  let (f,tail) ← calendar src
  if tail.isEmpty then return f
  let 84 :: time := tail | none
  let (f,rest) ← clock f time
  zone f rest

def Fields.wall (f : Fields) : Option Int := do
  guard (f.validYear && f.validOffset)
  guard (1 ≤ f.day ∧ f.day ≤ 31 ∧ f.minute < 60 ∧ f.second < 60 ∧ f.ms < 1000)
  guard (f.hour < 24 ∨ (f.hour = 24 ∧ f.minute + f.second + f.ms = 0))
  if h : 1 ≤ f.month ∧ f.month ≤ 12 then
    let m : Fin 12 := ⟨f.month-1,by omega⟩
    let day := Date.dayFromYear f.year + Date.monthStart f.year m + f.day - 1
    return day * 86400000 + f.hour * 3600000 + f.minute * 60000 + f.second * 1000 + f.ms
  none

def clipped (ms : Int) : Number :=
  if ms.natAbs ≤ 8640000000000000 then Number.ofInt ms else .nan

def Fields.resolve (f : Fields) (sys : TimeZone.System) : Number := Id.run do
  let some ms := f.wall | return .nan
  if let some delta := f.offset then return clipped (ms - delta)
  -- UTC's input is unrestricted. The Hour production bounds textual
  -- offsets only, not the integer returned for a named zone.
  -- A date-time that has no in-range instant and no prior supported
  -- local reading is unrecognizable. Date.parse specifies NaN in this
  -- case and cannot retry an expanded year via the host fallback.
  let some utc := TimeZone.utc? sys (.ofInt ms) | return .nan
  return Date.timeClip utc

def monthNumber (s : Units) : Option Nat := do
  let m ← (List.finRange 12).find? fun i => DateFn.monthName i == s
  return m.val + 1

def displayYear (src : Input) : Option (Int × Input) := do
  let (negative,ys) := match src with
    | 45 :: more => (true,more)
    | _ => (false,src)
  let ds := ys.takeWhile (· != 32)
  guard (4 ≤ ds.length)
  let y ← NumericText.readDigits decimal ds
  let 32 :: tail := ys.drop ds.length | none
  return (Number.signed negative y,tail)

/-- An integral-second instant plus an offset in milliseconds is displayed
without its local fractional second. Invert that projection using floor,
including for negative fractional seconds. -/
def undoDisplayedOffset (wall delta : Int) : Int := wall - delta / 1000 * 1000

theorem undoDisplayedOffset_exact (second delta : Int) :
    undoDisplayedOffset ((second * 1000 + delta) / 1000 * 1000) delta = second * 1000 := by
  unfold undoDisplayedOffset
  omega

def checkLocal (sys : TimeZone.System) (name : Number → Option JSString)
    (us : Units) (wall delta : Int) : Option Number :=
  let candidate := clipped (undoDisplayedOffset wall delta)
  if candidate.isNaN = false ∧ LocalDateFn.dateUnits sys candidate (name candidate) = us then
    some candidate
  else none

theorem checkLocal_sound (sys : TimeZone.System) (name : Number → Option JSString)
    (us : Units) (wall delta : Int) (tv : Number)
    (found : checkLocal sys name us wall delta = some tv) :
    tv.isNaN = false ∧ LocalDateFn.dateUnits sys tv (name tv) = us := by
  simp only [checkLocal] at found
  split at found
  · cases found
    assumption
  · contradiction

/-- The printed HHMM is a discriminator for repeated local readings, not
necessarily the entire offset. Consult the precise zone rules too. For
a sub-second transition, the displayed wall second can start on the other
side of the transition. Test the possible sub-minute corrections of the
printed offset in that case. A negative fractional second rounds down,
so the correction can be as large as one full minute. Each successful
candidate must reproduce the original weekday, clock, offset and label. -/
def displayedLocal (sys : TimeZone.System) (name : Number → Option JSString)
    (us : Units) (wall printed : Int) (negative : Bool) : Option Number := do
  let check := checkLocal sys name us wall
  let id := TimeZone.systemTimeZoneIdentifier sys
  if let some ns := TimeZone.parseTimeZoneOffsetString id then
    return ← check (TimeZone.offsetMilliseconds ns)
  if let some hit := check printed then return hit
  let rules := sys.database.rules id
  let possible := rules.instants (wall * TimeZone.nanosecondsPerMillisecond)
  let atInstant := fun ns => check (TimeZone.offsetMilliseconds (rules.offset ns))
  if let some hit := possible.findSome? atInstant then return hit
  let count := if negative then 60 else 59
  (List.range count).findSome? fun i => check (printed + Number.signed negative ((i+1)*1000))

/-- The two English forms emitted by Date objects. Only exact renderings
are accepted here. Other formats are left to the implementation. -/
def displayed (r : Realm) (s : JSString) : Option Number := do
  let us := s.val
  let utc := us[3]? == some 44
  let rest := us.drop (if utc then 5 else 4)
  let month ← monthNumber ((rest.drop (if utc then 3 else 0)).take 3)
  let (day,_) ← digits 2 ((rest.drop (if utc then 0 else 4)).map Fin.val)
  let (y,tail) ← displayYear ((rest.drop 7).map Fin.val)
  let (f,zoneText) ← clock {year := y,month,day} tail
  let 32 :: 71 :: 77 :: 84 :: offset := zoneText | none
  let wall ← f.wall
  if utc then
    let candidate := clipped wall
    let t ← DateFn.timeValue candidate
    guard (DateFn.utcUnits (DateFn.parts t) = us)
    return candidate
  let sign :: a :: b :: c :: d :: _ := offset | none
  let zoned ← zone f [sign,a,b,58,c,d]
  guard zoned.validOffset
  let printed ← zoned.offset
  displayedLocal r.timeZone r.timeZoneName us wall printed (sign == 45)

def parse (r : Realm) (s : JSString) : Number :=
  match readISO (s.val.map Fin.val) with
  | some f => f.resolve r.timeZone
  | none => match displayed r s with
    | some n => n
    | none => match r.dateFallback s with
      | some t => .ofInt t.val
      | none => .nan

end DateParse

def dateParse (r : Realm) (v : Value) : Program Value := do
  return .number (DateParse.parse r (← interpret (toJSString r.options v)))

def dateNow : Program Number := do return .ofInt (← Program.issue .now).val

def singleDateValue (r : Realm) (v : Value) : Program Number := do
  if let .object obj := v then
    if let some tv := (← read obj).dateValue then return tv
  let prim ← interpret (toPrimitive r.options v)
  if let .string s := prim.val then return DateParse.parse r s
  interpret (toNumber r.options prim.val)

def dateInput (r : Realm) (args : List Value) : Program Number :=
  match args with
  | [] => dateNow
  | [v] => do pure (Date.timeClip (← singleDateValue r v))
  | _ => do
    let wall ← DateFn.fromArguments r args
    return Date.timeClip (← LocalDateFn.convertUTC r.timeZone wall)

def dateConstructor (r : Realm) (nt : ObjectId) (args : List Value) : Program ObjectId := do
  let dv ← dateInput r args
  let obj ← ordinaryCreateFromConstructor r nt Realm.dateProto ["DateValue"]
  write obj {(← read obj).initializeSlots ["DateValue"] with dateValue := some dv}
  return obj

def dateCall (r : Realm) : Program Value := do
  return .string (← LocalDateFn.toDateString r (← dateNow))

end Ecma262.Runtime
