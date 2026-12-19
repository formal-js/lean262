module

public import Ecma262.TimeZone
public import Ecma262.Runtime.DateMethods
public import Ecma262.Runtime.LocalDateIds

@[expose] public section

namespace Ecma262.Runtime
namespace LocalDateFn

/-- LocalTime can fall outside the TimeClip interval at either endpoint.
Use the unbounded Gregorian calendar on its integral millisecond value. -/
def parts (ms : Int) : DateFn.Parts :=
  {day := TimeZone.day ms,timeWithinDay := TimeZone.timeWithinDay ms,
   year := TimeZone.yearFromTime ms,month := TimeZone.monthFromTime ms,date := TimeZone.dateFromTime ms,
   weekDay := ⟨(TimeZone.weekDay ms).toNat, by unfold TimeZone.weekDay; omega⟩,
   hour := TimeZone.hourFromTime ms,minute := TimeZone.minuteFromTime ms,
   second := TimeZone.secondFromTime ms,millisecond := TimeZone.millisecondFromTime ms}

def localParts (sys : TimeZone.System) (tv : Number) : DateFn.Parts :=
  parts (TimeZone.localTime sys tv).intForBits

def zoneName : Option JSString → Units
  | none => []
  | some s => [32,40] ++ s.val ++ [41]

def offsetText (offsetMilliseconds : Int) : Units :=
  let absMS := (Number.ofInt offsetMilliseconds.natAbs).intForBits
  let hour := DateFn.padded (TimeZone.hourFromTime absMS).toNat 2
  let minute := DateFn.padded (TimeZone.minuteFromTime absMS).toNat 2
  (if offsetMilliseconds < 0 then 45 else 43) :: hour ++ minute

def timeZoneString (sys : TimeZone.System) (tv : Number) (name : Option JSString) : Units :=
  let ns := TimeZone.localOffsetNanoseconds sys tv
  offsetText (TimeZone.offsetMilliseconds ns) ++ zoneName name

def dateUnits (sys : TimeZone.System) (tv : Number) (name : Option JSString) : Units :=
  let p := localParts sys tv
  DateFn.dateString p ++ [32] ++ DateFn.timeString p ++ timeZoneString sys tv name

def toDateString (r : Realm) (tv : Number) : Program JSString := do
  if tv.isNaN then return lit "Invalid Date"
  buildString (dateUnits r.timeZone tv (r.timeZoneName tv))

def get (sys : TimeZone.System) (tv : Number) (field : DateFn.Parts → Int) : Number :=
  if tv.isNaN then .nan else Number.ofInt (field (localParts sys tv))

def getTimezoneOffset (sys : TimeZone.System) (tv : Number) : Number :=
  if tv.isNaN then .nan
  else (tv.subtract (TimeZone.localTime sys tv)).divide (Number.ofInt 60000)

/-- Do not reach the write or TimeClip when the named-zone step lacks
its required instant. Nonfinite input still has a specified NaN result. -/
def convertUTC (sys : TimeZone.System) (t : Number) : Program Number :=
  match TimeZone.utc? sys t with
  | none => required none
  | some v => .done v

def storeLocal (sys : TimeZone.System) (obj : ObjectId) (wall : Number) : Program Value := do
  DateFn.store obj (← convertUTC sys wall)

def setFullYear (r : Realm) (obj : ObjectId) (tv : Number) (args : List Value) :
    Program Value := do
  let year ← interpret (toNumber r.options (argument args 0))
  let p := if tv.isNaN then parts 0 else localParts r.timeZone tv
  let month ← DateFn.optionalNumber r args 1
  let day ← DateFn.optionalNumber r args 2
  let newDate := DateFn.replaceField p .fullYear ⟨year,month,day,none⟩
  storeLocal r.timeZone obj newDate

def set (r : Realm) (obj : ObjectId) (tv : Number) (field : DateComponent) (args : List Value) :
    Program Value := do
  if field == .fullYear then return ← setFullYear r obj tv args
  let values ← DateFn.setterInput r field args
  if tv.isNaN then return .number .nan
  let date := DateFn.replaceField (localParts r.timeZone tv) field values
  storeLocal r.timeZone obj date

def getYear (sys : TimeZone.System) (tv : Number) : Number :=
  if tv.isNaN then .nan
  else (Number.ofInt (localParts sys tv).year).subtract (Number.ofInt 1900)

def setYear (r : Realm) (obj : ObjectId) (tv : Number) (year : Value) : Program Value := do
  let p := if tv.isNaN then parts 0 else localParts r.timeZone tv
  let fullYear := Date.makeFullYear (← interpret (toNumber r.options year))
  let date := DateFn.replaceField p .fullYear ⟨fullYear,none,none,none⟩
  storeLocal r.timeZone obj date

end LocalDateFn

def localDateMethod (r : Realm) (op : LocalDateMethod) (recv : Value) (args : List Value) :
    Program Value := do
  let (obj,tv) ← DateFn.requireDate recv
  match op with
  | .get field =>
    return .number (LocalDateFn.get r.timeZone tv (fun p => DateFn.fieldValue p field))
  | .getDay => return .number (LocalDateFn.get r.timeZone tv (fun p => p.weekDay.val))
  | .getTimezoneOffset => return .number (LocalDateFn.getTimezoneOffset r.timeZone tv)
  | .set field => LocalDateFn.set r obj tv field args
  | .toString => return .string (← LocalDateFn.toDateString r tv)
  | .toDateString =>
    if tv.isNaN then return .string (lit "Invalid Date")
    return .string (← buildString (DateFn.dateString (LocalDateFn.localParts r.timeZone tv)))
  | .toTimeString =>
    if tv.isNaN then return .string (lit "Invalid Date")
    let time := DateFn.timeString (LocalDateFn.localParts r.timeZone tv)
    let offset := LocalDateFn.timeZoneString r.timeZone tv (r.timeZoneName tv)
    return .string (← buildString (time ++ offset))
  | .getYear => return .number (LocalDateFn.getYear r.timeZone tv)
  | .setYear => LocalDateFn.setYear r obj tv (argument args 0)

def localDateMethods : List (JSString × Nat × LocalDateMethod) :=
  [(lit "getDate",0,.get .date),(lit "getDay",0,.getDay),(lit "getFullYear",0,.get .fullYear),
   (lit "getHours",0,.get .hours),(lit "getMilliseconds",0,.get .milliseconds),
   (lit "getMinutes",0,.get .minutes),(lit "getMonth",0,.get .month),
   (lit "getSeconds",0,.get .seconds),(lit "getTimezoneOffset",0,.getTimezoneOffset),
   (lit "setDate",1,.set .date),(lit "setFullYear",3,.set .fullYear),(lit "setHours",4,.set .hours),
   (lit "setMilliseconds",1,.set .milliseconds),(lit "setMinutes",3,.set .minutes),
   (lit "setMonth",2,.set .month),(lit "setSeconds",2,.set .seconds),
   (lit "toDateString",0,.toDateString),(lit "toTimeString",0,.toTimeString),(lit "toString",0,.toString)]

def legacyDateMethods : List (JSString × Nat × LocalDateMethod) :=
  [(lit "getYear",0,.getYear),(lit "setYear",1,.setYear)]

end Ecma262.Runtime
