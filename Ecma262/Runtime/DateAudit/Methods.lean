module

public import Ecma262.Runtime.DateAudit.Setters
public import Ecma262.Runtime.DateAudit.Generic

@[expose] public section

namespace Ecma262.Runtime.DateAudit
open ReferenceRecords OperatorsAudit DateFn
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {r : Realm} {tv : Number}

def rendered (us : Units) : Effect Value :=
  followed (TemplateAudit.concatenate us) fun text => success (.string text)

def readUTC (tv : Number) (field : Parts → Int) : Effect Value :=
  if tv.isNaN then success (.number .nan)
  else followed (extract (timeValue tv)) fun t => success (.number (.ofInt (field (parts t))))

theorem run_readUTC (field : Parts → Int) : run δ (getUTC tv field) = readUTC tv field := by
  simp only [getUTC,readUTC]
  split <;> simp only [Bind.bind,pure,run_bind,run_extract,run_done]

def iso (tv : Number) : Effect Value :=
  if tv.isNaN then failure .rangeError
  else followed (extract (timeValue tv)) fun t =>
    if (parts t).year.natAbs > 999999 then failure .rangeError
    else rendered (isoUnits (parts t))

theorem run_iso : run δ (DateFn.toISOString tv) = iso tv := by
  simp only [DateFn.toISOString,iso,Bind.bind]
  split
  · exact run_raise _
  rw [run_bind,run_extract]
  congr 1; funext t
  split
  · exact run_raise _
  · simp only [pure,run_bind,TemplateAudit.joined,run_done,rendered]

def utcString (tv : Number) : Effect Value :=
  if tv.isNaN then success (.string (lit "Invalid Date"))
  else followed (extract (timeValue tv)) fun t => rendered (utcUnits (parts t))

theorem run_utcString : run δ (DateFn.toUTCString tv) = utcString tv := by
  simp only [DateFn.toUTCString,utcString]
  split <;> simp only [Bind.bind,pure,run_bind,run_extract,TemplateAudit.joined,run_done,rendered]

/-- All ordinary methods check the slot before doing anything else.
toJSON and @@toPrimitive bypass verify entirely. -/
inductive Operation where
  | standard (op : DateMethod)
  | zone (op : LocalDateMethod)
  | locale (style : LocaleDateStyle)
  deriving DecidableEq

def Operation.code : Operation → Builtin
  | .standard op => .date op
  | .zone op => .localDate op
  | .locale style => .localeFormat (.date style)

def Operation.program (r : Realm) (recv : Value) (args : List Value) : Operation → Program Value
  | .standard op => dateMethod r op recv args
  | .zone op => localDateMethod r op recv args
  | .locale style => LocaleFormat.date r style recv

def localeInput (r : Realm) (tv : Number) : Effect LocaleDateInput :=
  let zone := TimeZone.systemTimeZoneIdentifier r.timeZone
  if tv.isNaN then success (.invalid zone)
  else followed (extract (timeValue tv)) fun utc =>
    success (.instant utc (TimeZone.localTime r.timeZone tv).intForBits
      (TimeZone.localOffsetNanoseconds r.timeZone tv) zone (r.timeZoneName tv))

theorem run_localeInput : run δ (LocaleFormat.dateInput r tv) = localeInput r tv := by
  simp only [LocaleFormat.dateInput,localeInput]
  split <;> simp only [Bind.bind,pure,run_bind,run_extract,run_done]

def formatted (r : Realm) (tv : Number) (units : Parts → Units) : Effect Value :=
  if tv.isNaN then success (.string (lit "Invalid Date"))
  else rendered (units (LocalDateFn.localParts r.timeZone tv))

def localResult (r : Realm) (tv : Number) (field : Parts → Int) : Effect Value :=
  if tv.isNaN then success (.number .nan)
  else success (.number (.ofInt (field (LocalDateFn.localParts r.timeZone tv))))

def zoneEffect (δ : Dispatch) (r : Realm) (op : LocalDateMethod) (args : List Value)
    (obj : ObjectId) (old : Number) : Effect Value :=
  let zone := LocalDateFn.timeZoneString r.timeZone old (r.timeZoneName old)
  match op with
  | .get field => localResult r old (fun p => fieldValue p field)
  | .getDay => localResult r old (fun p => p.weekDay.val)
  | .getTimezoneOffset =>
    if old.isNaN then success (.number .nan)
    else success (.number ((old.subtract (TimeZone.localTime r.timeZone old)).divide (.ofInt 60000)))
  | .getYear =>
    if old.isNaN then success (.number .nan)
    else success (.number ((Number.ofInt (LocalDateFn.localParts r.timeZone old).year).subtract
      (.ofInt 1900)))
  | .set field => setLocal δ r obj old field args
  | .setYear => setYear δ r obj old (argument args 0)
  | .toDateString => formatted r old dateString
  | .toTimeString => formatted r old (fun p => timeString p ++ zone)
  | .toString => formatted r old (fun p => dateString p ++ [32] ++ timeString p ++ zone)

def action (δ : Dispatch) (r : Realm) (recv : Value) (args : List Value) :
    Operation → Effect Value
  | .standard .toJSON => json δ r recv
  | .standard .toPrimitive => primitive δ recv (argument args 0)
  | .standard .getTime | .standard .valueOf =>
    followed (verify recv) fun slot => success (.number slot.2)
  | .standard .getUTCDay => followed (verify recv) fun slot => readUTC slot.2 (fun p => p.weekDay.val)
  | .standard (.getUTC fld) => followed (verify recv) fun slot =>
    readUTC slot.2 (fun p => fieldValue p fld)
  | .standard .setTime => followed (verify recv) fun slot =>
    followed (convert δ r (argument args 0)) (store slot.1)
  | .standard (.setUTC fld) => followed (verify recv) fun slot => setUTC δ r slot.1 slot.2 fld args
  | .standard .toISOString => followed (verify recv) fun slot => iso slot.2
  | .standard .toUTCString => followed (verify recv) fun slot => utcString slot.2
  | .zone op => followed (verify recv) fun slot => zoneEffect δ r op args slot.1 slot.2
  | .locale style => followed (verify recv) fun slot =>
    followed (localeInput r slot.2) fun input => success (.string (r.localeFormatPolicy.date style input))

theorem operational (op : Operation) (recv : Value) (args : List Value) :
    run δ (op.program r recv args) = action δ r recv args op := by
  cases op with
  | standard op =>
    cases op <;> simp only [Operation.program,dateMethod,Bind.bind,pure,run_bind,run_done,action,
      run_verify,run_readUTC,run_setUTC,run_iso,run_utcString,run_json,run_primitive,run_store,
      run_coercion,convert]
  | locale style =>
    simp only [Operation.program,LocaleFormat.date,Bind.bind,pure,run_bind,run_done,action,
      run_verify,run_localeInput]
  | zone op =>
    simp only [Operation.program,localDateMethod,Bind.bind,pure,run_bind,run_verify,action]
    congr 1; funext slot
    rcases slot with ⟨o,old⟩
    cases op <;> simp only [zoneEffect,run_setLocal,run_setYear]
    all_goals
      cases eq : old.isNaN <;>
        simp only [LocalDateFn.get,LocalDateFn.getTimezoneOffset,LocalDateFn.getYear,
          LocalDateFn.toDateString,LocalDateFn.dateUnits,formatted,localResult,eq,
          Bool.false_eq_true,ite_false,ite_true,pure,run_bind,run_done,
          TemplateAudit.joined,rendered,followed_success]

end Ecma262.Runtime.DateAudit
