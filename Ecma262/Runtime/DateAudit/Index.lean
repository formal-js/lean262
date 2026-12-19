module

public import Ecma262.Runtime.DateAudit.Installation

@[expose] public section

namespace Ecma262.Runtime.DateAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Names and lengths prescribed by the individual Date.prototype clauses. -/
def Operation.name : Operation → JSString
  | .standard .getTime => lit "getTime"
  | .standard .valueOf => lit "valueOf"
  | .standard .getUTCDay => lit "getUTCDay"
  | .standard (.getUTC .date) => lit "getUTCDate"
  | .standard (.getUTC .fullYear) => lit "getUTCFullYear"
  | .standard (.getUTC .hours) => lit "getUTCHours"
  | .standard (.getUTC .milliseconds) => lit "getUTCMilliseconds"
  | .standard (.getUTC .minutes) => lit "getUTCMinutes"
  | .standard (.getUTC .month) => lit "getUTCMonth"
  | .standard (.getUTC .seconds) => lit "getUTCSeconds"
  | .standard .setTime => lit "setTime"
  | .standard (.setUTC .date) => lit "setUTCDate"
  | .standard (.setUTC .fullYear) => lit "setUTCFullYear"
  | .standard (.setUTC .hours) => lit "setUTCHours"
  | .standard (.setUTC .milliseconds) => lit "setUTCMilliseconds"
  | .standard (.setUTC .minutes) => lit "setUTCMinutes"
  | .standard (.setUTC .month) => lit "setUTCMonth"
  | .standard (.setUTC .seconds) => lit "setUTCSeconds"
  | .standard .toISOString => lit "toISOString"
  | .standard .toUTCString => lit "toUTCString"
  | .standard .toJSON => lit "toJSON"
  | .standard .toPrimitive => lit "[Symbol.toPrimitive]"
  | .zone .getDay => lit "getDay"
  | .zone (.get .date) => lit "getDate"
  | .zone (.get .fullYear) => lit "getFullYear"
  | .zone (.get .hours) => lit "getHours"
  | .zone (.get .milliseconds) => lit "getMilliseconds"
  | .zone (.get .minutes) => lit "getMinutes"
  | .zone (.get .month) => lit "getMonth"
  | .zone (.get .seconds) => lit "getSeconds"
  | .zone .getTimezoneOffset => lit "getTimezoneOffset"
  | .zone (.set .date) => lit "setDate"
  | .zone (.set .fullYear) => lit "setFullYear"
  | .zone (.set .hours) => lit "setHours"
  | .zone (.set .milliseconds) => lit "setMilliseconds"
  | .zone (.set .minutes) => lit "setMinutes"
  | .zone (.set .month) => lit "setMonth"
  | .zone (.set .seconds) => lit "setSeconds"
  | .zone .toDateString => lit "toDateString"
  | .zone .toString => lit "toString"
  | .zone .toTimeString => lit "toTimeString"
  | .zone .getYear => lit "getYear"
  | .zone .setYear => lit "setYear"
  | .locale .date => lit "toLocaleDateString"
  | .locale .dateTime => lit "toLocaleString"
  | .locale .time => lit "toLocaleTimeString"

def Operation.length : Operation → Nat
  | .standard (.setUTC f) | .zone (.set f) => f.arity
  | .standard .setTime | .standard .toJSON | .standard .toPrimitive | .zone .setYear => 1
  | _ => 0

def Operation.enabled (getter setter : Bool) : Operation → Prop
  | .zone .getYear => getter = true
  | .zone .setYear => setter = true
  | _ => True

def Operation.prop (op : Operation) : Option JSString :=
  if op = .standard .toPrimitive then none else some op.name

def Operation.row (alias : Bool) (op : Operation) : Row :=
  {name := op.prop,source := .function op.name op.length op.code,
   writable := decide (op ≠ .standard .toPrimitive),
   aliasGMT := alias && decide (op = .standard .toUTCString)}

theorem Operation.member (r : Realm) (op : Operation) (alias getter setter : Bool)
    (on : op.enabled getter setter) : op.row alias ∈ rows r alias getter setter := by
  cases op with
  | standard op =>
    by_cases symbolCase : op = .toPrimitive
    · subst op
      cases alias <;> exact List.mem_append_right _ (.head _)
    have mem : ((Operation.standard op).name,(Operation.standard op).length,op) ∈ dateMethods := by
      cases op with
      | toPrimitive => contradiction
      | getUTC f | setUTC f => cases f <;> decide +kernel
      | _ => decide +kernel
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.mpr ⟨_,mem,?_⟩))))
    cases op <;> first | contradiction | rfl
  | locale style =>
    have mem : ((Operation.locale style).name,0,LocaleFormatMethod.date style) ∈
        LocaleFormat.dateMethods := by cases style <;> decide +kernel
    cases alias <;> exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨_,mem,rfl⟩)))
  | zone op =>
    have mem : ((Operation.zone op).name,(Operation.zone op).length,op) ∈
        localDateMethods ++ extension getter setter := by
      cases op with
      | getYear =>
        change getter = true at on
        subst getter
        exact List.mem_append_right _ (.head _)
      | setYear =>
        change setter = true at on
        subst setter
        apply List.mem_append_right
        cases getter <;> decide +kernel
      | get f | set f => apply List.mem_append_left; cases f <;> decide +kernel
      | _ => apply List.mem_append_left; decide +kernel
    cases alias <;> exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,mem,rfl⟩))

end Ecma262.Runtime.DateAudit
