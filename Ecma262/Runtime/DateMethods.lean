module

public import Ecma262.Date
public import Ecma262.Runtime.DateMethodIds
public import Ecma262.Runtime.Keyed

@[expose] public section

namespace Ecma262.Runtime

def DateComponent.arity : DateComponent → Nat
  | .fullYear | .minutes => 3
  | .month | .seconds => 2
  | .hours => 4
  | .date | .milliseconds => 1

namespace DateFn

/-- Local calendar calculations can reuse formatting and field replacement
even when their intermediate time is outside the UTC TimeClip interval. -/
structure Parts where
  day : Int
  timeWithinDay : Int
  year : Int
  month : Fin 12
  date : Int
  weekDay : Fin 7
  hour : Int
  minute : Int
  second : Int
  millisecond : Int

def parts (t : Date.Time) : Parts :=
  {day := Date.day t,timeWithinDay := Date.timeWithinDay t,year := Date.yearFromTime t,
   month := Date.monthFromTime t,date := Date.dateFromTime t,
   weekDay := ⟨(Date.weekDay t).toNat, by unfold Date.weekDay; omega⟩,
   hour := Date.hourFromTime t,minute := Date.minuteFromTime t,
   second := Date.secondFromTime t,millisecond := Date.millisecondFromTime t}

def fieldValue (p : Parts) : DateComponent → Int
  | .fullYear => p.year
  | .month => p.month.val
  | .date => p.date
  | .hours => p.hour
  | .minutes => p.minute
  | .seconds => p.second
  | .milliseconds => p.millisecond

def timeValue (n : Number) : Option Date.Time :=
  if n.isIntegral then
    if h : -8640000000000000 ≤ n.intForBits ∧ n.intForBits ≤ 8640000000000000 then
      some ⟨n.intForBits,h⟩
    else none
  else none

def requireDate (recv : Value) : Program (ObjectId × Number) := do
  let o ← requireObject recv
  let some tv := (← read o).dateValue | .raise .typeError
  return (o,tv)

/-- User conversions may have changed other slots or properties of o. -/
def store (o : ObjectId) (date : Number) : Program Value := do
  let clipped := Date.timeClip date
  write o {← read o with dateValue := some clipped}
  return .number clipped

def optionalNumber (r : Realm) (args : List Value) (i : Nat) : Program (Option Number) := do
  let some x := args[i]? | return none
  return some (← interpret (toNumber r.options x))

/-- The shared multi-argument computation stops before UTC conversion
or clipping. Optional arguments default only when absent. -/
def fromArguments (r : Realm) (args : List Value) : Program Number := do
  let y ← interpret (toNumber r.options (argument args 0))
  let m := (← optionalNumber r args 1).getD .zero
  let d := (← optionalNumber r args 2).getD .one
  let h := (← optionalNumber r args 3).getD .zero
  let min := (← optionalNumber r args 4).getD .zero
  let s := (← optionalNumber r args 5).getD .zero
  let ms := (← optionalNumber r args 6).getD .zero
  return Date.makeDate (Date.makeDay (Date.makeFullYear y) m d) (Date.makeTime h min s ms)

structure SetterInput where
  first : Number
  second : Option Number
  third : Option Number
  fourth : Option Number

def setterInput (r : Realm) (field : DateComponent) (args : List Value) :
    Program SetterInput := do
  let x ← interpret (toNumber r.options (argument args 0))
  let y ← if field.arity ≥ 2 then optionalNumber r args 1 else pure none
  let z ← if field.arity ≥ 3 then optionalNumber r args 2 else pure none
  let w ← if field.arity ≥ 4 then optionalNumber r args 3 else pure none
  return ⟨x,y,z,w⟩

def replaceField (p : Parts) (field : DateComponent) (v : SetterInput) : Number :=
  let changeDate := fun y m d =>
    Date.makeDate (Date.makeDay y m d) (Number.ofInt p.timeWithinDay)
  let changeTime := fun h m s ms =>
    Date.makeDate (Number.ofInt p.day) (Date.makeTime h m s ms)
  let year := Number.ofInt p.year
  let month := Number.ofInt p.month.val
  let date := Number.ofInt p.date
  let hour := Number.ofInt p.hour
  let minute := Number.ofInt p.minute
  let second := Number.ofInt p.second
  let ms := Number.ofInt p.millisecond
  match field with
  | .fullYear => changeDate v.first (v.second.getD month) (v.third.getD date)
  | .month => changeDate year v.first (v.second.getD date)
  | .date => changeDate year month v.first
  | .hours => changeTime v.first (v.second.getD minute) (v.third.getD second) (v.fourth.getD ms)
  | .minutes => changeTime hour v.first (v.second.getD second) (v.third.getD ms)
  | .seconds => changeTime hour minute v.first (v.second.getD ms)
  | .milliseconds => changeTime hour minute second v.first

def getUTC (tv : Number) (field : Parts → Int) : Program Value := do
  if tv.isNaN then return .number .nan
  let t ← required (timeValue tv)
  return .number (Number.ofInt (field (parts t)))

/-- Keep the original time across all user conversions. With the exception
of setUTCFullYear, invalid dates return NaN after conversion without a write. -/
def setUTC (r : Realm) (o : ObjectId) (old : Number) (field : DateComponent) (args : List Value) :
    Program Value := do
  let tv := if field == .fullYear && old.isNaN then Number.zero else old
  let input ← setterInput r field args
  if tv.isNaN then return .number .nan
  let t ← required (timeValue tv)
  store o (replaceField (parts t) field input)

def padded (n width : Nat) : Units :=
  let ds := digits decimal n
  List.replicate (width - ds.length) 48 ++ ds

def isoYear (y : Int) : Units :=
  if 0 ≤ y ∧ y ≤ 9999 then padded y.toNat 4
  else (if y < 0 then 45 else 43) :: padded y.natAbs 6

def timeFields (p : Parts) : Units :=
  padded p.hour.toNat 2 ++ [58] ++ padded p.minute.toNat 2 ++ [58] ++ padded p.second.toNat 2

def isoUnits (p : Parts) : Units :=
  isoYear p.year ++ [45] ++ padded (p.month.val+1) 2 ++ [45] ++ padded p.date.toNat 2 ++
  [84] ++ timeFields p ++ [46] ++ padded p.millisecond.toNat 3 ++ [90]

def toISOString (tv : Number) : Program Value := do
  if tv.isNaN then return ← .raise .rangeError
  let p := parts (← required (timeValue tv))
  if p.year.natAbs > 999999 then return ← .raise .rangeError
  return .string (← buildString (isoUnits p))

def weekdayName (i : Fin 7) : Units :=
  literalUnits (#["Sun","Mon","Tue","Wed","Thu","Fri","Sat"][i.val]'(by exact i.isLt))

def monthName (i : Fin 12) : Units :=
  literalUnits (#["Jan","Feb","Mar","Apr","May","Jun","Jul","Aug","Sep","Oct","Nov","Dec"][i.val]'(by exact i.isLt))

def yearFields (y : Int) : Units :=
  (if y < 0 then [45] else []) ++ padded y.natAbs 4

def dateString (p : Parts) : Units :=
  weekdayName p.weekDay ++ [32] ++ monthName p.month ++ [32] ++ padded p.date.toNat 2 ++
  [32] ++ yearFields p.year

def timeString (p : Parts) : Units := timeFields p ++ literalUnits " GMT"

def utcUnits (p : Parts) : Units :=
  weekdayName p.weekDay ++ [44,32] ++ padded p.date.toNat 2 ++ [32] ++ monthName p.month ++
  [32] ++ yearFields p.year ++ [32] ++ timeString p

def toUTCString (tv : Number) : Program Value := do
  if tv.isNaN then return .string (lit "Invalid Date")
  let p := parts (← required (timeValue tv))
  return .string (← buildString (utcUnits p))

def toJSON (r : Realm) (recv : Value) : Program Value := do
  let obj ← toObject r recv
  let tv ← interpret (toPrimitive r.options (.object obj) .number)
  if let .number n := tv.val then
    unless n.isFinite do return .null
  invokeValue r (.object obj) (key "toISOString")

def symbolToPrimitive (recv hint : Value) : Program Value := do
  let obj ← requireObject recv
  let .string s := hint | .raise .typeError
  unless [Hint.string.text,Hint.number.text,Hint.default.text].contains s do return ← .raise .typeError
  let first := if s == Hint.number.text then Hint.number else Hint.string
  return (← interpret (ordinaryToPrimitive obj first)).val

end DateFn

def dateUTC (r : Realm) (args : List Value) : Program Value := do
  return .number (Date.timeClip (← DateFn.fromArguments r args))

def dateMethod (r : Realm) (op : DateMethod) (recv : Value) (args : List Value) :
    Program Value := do
  match op with
  | .toJSON => DateFn.toJSON r recv
  | .toPrimitive => DateFn.symbolToPrimitive recv (argument args 0)
  | .valueOf | .getTime => return .number (← DateFn.requireDate recv).2
  | .getUTCDay =>
    DateFn.getUTC (← DateFn.requireDate recv).2 (fun p => p.weekDay.val)
  | .getUTC field =>
    DateFn.getUTC (← DateFn.requireDate recv).2 (fun p => DateFn.fieldValue p field)
  | .setTime =>
    let (o,_) ← DateFn.requireDate recv
    DateFn.store o (← interpret (toNumber r.options (argument args 0)))
  | .setUTC field =>
    let (o,tv) ← DateFn.requireDate recv
    DateFn.setUTC r o tv field args
  | .toISOString => DateFn.toISOString (← DateFn.requireDate recv).2
  | .toUTCString => DateFn.toUTCString (← DateFn.requireDate recv).2

def dateMethods : List (JSString × Nat × DateMethod) :=
  [(lit "getTime",0,.getTime),(lit "valueOf",0,.valueOf),
   (lit "getUTCDate",0,.getUTC .date),(lit "getUTCDay",0,.getUTCDay),
   (lit "getUTCFullYear",0,.getUTC .fullYear),(lit "getUTCHours",0,.getUTC .hours),
   (lit "getUTCMilliseconds",0,.getUTC .milliseconds),(lit "getUTCMinutes",0,.getUTC .minutes),
   (lit "getUTCMonth",0,.getUTC .month),(lit "getUTCSeconds",0,.getUTC .seconds),
   (lit "setTime",1,.setTime),(lit "setUTCDate",1,.setUTC .date),
   (lit "setUTCFullYear",3,.setUTC .fullYear),(lit "setUTCHours",4,.setUTC .hours),
   (lit "setUTCMilliseconds",1,.setUTC .milliseconds),(lit "setUTCMinutes",3,.setUTC .minutes),
   (lit "setUTCMonth",2,.setUTC .month),(lit "setUTCSeconds",2,.setUTC .seconds),
   (lit "toISOString",0,.toISOString),(lit "toUTCString",0,.toUTCString),(lit "toJSON",1,.toJSON)]

end Ecma262.Runtime
