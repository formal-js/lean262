module

public import Ecma262.Runtime.LocaleFormatPolicy
public import Ecma262.Runtime.Primitives
public import Ecma262.Runtime.DateMethods

@[expose] public section

namespace Ecma262.Runtime

namespace LocaleFormat

/-- Use the intrinsic decimal operation in the explicitly permitted
ToString case. This never performs a property lookup on the receiver. -/
def renderNumber (policy : LocaleNotation Number) (x : Number) : Program JSString := do
  match policy with
  | .decimal => return (← Program.issue (.format x decimal)).val
  | .localized _ render => return (render x).val

def renderBigInt (policy : LocaleNotation Int) (x : Int) : Program JSString := do
  match policy with
  | .decimal => return (← Program.issue (.bigText x decimal)).val
  | .localized _ render => return (render x).val

def number (r : Realm) (recv : Value) : Program Value := do
  let x ← thisNumberValue recv
  return .string (← renderNumber r.localeFormatPolicy.number x)

def bigint (r : Realm) (recv : Value) : Program Value := do
  let x ← thisBigIntValue recv
  return .string (← renderBigInt r.localeFormatPolicy.bigint x)

/-- LocalTime uses the offset at the instant, not the offset at the
time of formatting. It may take a TimeClip endpoint outside the time
value range. NaN denotes no instant and never triggers an offset lookup. -/
def dateInput (r : Realm) (tv : Number) : Program LocaleDateInput := do
  let zone := TimeZone.systemTimeZoneIdentifier r.timeZone
  if tv.isNaN then return .invalid zone
  let utc ← required (DateFn.timeValue tv)
  let localMS := (TimeZone.localTime r.timeZone tv).intForBits
  let offset := TimeZone.localOffsetNanoseconds r.timeZone tv
  return .instant utc localMS offset zone (r.timeZoneName tv)

def date (r : Realm) (style : LocaleDateStyle) (recv : Value) : Program Value := do
  let (_,tv) ← DateFn.requireDate recv
  let input ← dateInput r tv
  return .string (r.localeFormatPolicy.date style input)

def dateMethods : List (JSString × Nat × LocaleFormatMethod) :=
  [(lit "toLocaleDateString",0,.date .date),
   (lit "toLocaleString",0,.date .dateTime),
   (lit "toLocaleTimeString",0,.date .time)]

end LocaleFormat

/-- The non-ECMA-402 branch leaves both reserved positions untouched. -/
def localeFormatMethod (r : Realm) (op : LocaleFormatMethod) (recv : Value)
    (_args : List Value) : Program Value :=
  match op with
  | .number => LocaleFormat.number r recv
  | .bigint => LocaleFormat.bigint r recv
  | .date style => LocaleFormat.date r style recv

end Ecma262.Runtime
