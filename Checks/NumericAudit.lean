import Ecma262.Runtime.DateParse
import Checks.TimeZone

namespace Checks.NumericAudit
open Ecma262 Ecma262.Runtime

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- Every possible truncated sub-minute component is covered by the
display parser. On the negative side, floor can carry to -60 seconds. -/
theorem printedMinuteCandidates (wall printed : Int) (remainder : Nat)
    (bound : remainder < 60000) (negative : Bool) (wholeMinute : printed % 60000 = 0) :
    let target := DateParse.undoDisplayedOffset wall (printed + Number.signed negative remainder)
    target = DateParse.undoDisplayedOffset wall printed ∨
    ∃ i ∈ List.range (if negative then 60 else 59),
      target = DateParse.undoDisplayedOffset wall (printed + Number.signed negative ((i+1)*1000)) := by
  cases negative
  · simp only [DateParse.undoDisplayedOffset, Number.signed, Bool.false_eq_true, ite_false, List.mem_range]
    by_cases small : remainder < 1000
    · left; omega
    · right; exact ⟨remainder / 1000 - 1, by omega, by omega⟩
  · simp only [DateParse.undoDisplayedOffset, Number.signed, ite_true, List.mem_range]
    by_cases zero : remainder = 0
    · left; omega
    · right; exact ⟨(remainder - 1) / 1000, by omega, by omega⟩

/-- §21.4.3.2 recommends a zero-millisecond round trip. The offset
grammar admits an offset with seconds, but TimeZoneString emits HHMM. -/
def secondsOffset : Ecma262.TimeZone.System :=
  .configured TimeZone.utcDatabase (lit "+00:00:30") (.inl (by decide +kernel))

def epochString := lit "Thu Jan 01 1970 00:00:30 GMT+0000"

theorem renderedEpoch :
    LocalDateFn.dateUnits secondsOffset .zero none = epochString.val := by decide +kernel

theorem parseRenderedEpoch (r : Realm) :
    DateParse.parse { r with
      timeZone := secondsOffset
      timeZoneName := fun _ => none
      dateFallback := fun _ => none } epochString = .zero := by
  have hi : DateParse.readISO (epochString.val.map Fin.val) = none := by decide +kernel
  simp only [DateParse.parse, hi, DateParse.displayed]
  decide +kernel

def negativeFraction : Ecma262.TimeZone.System :=
  .configured TimeZone.utcDatabase (lit "-00:00:00.001") (.inl (by decide +kernel))

def previousSecond := lit "Wed Dec 31 1969 23:59:59 GMT-0000 (Z)"

theorem negativeFractionRender :
    LocalDateFn.dateUnits negativeFraction .zero (some (lit "Z")) =
      previousSecond.val := by decide +kernel

theorem negativeFractionParse (r : Realm) :
    DateParse.displayed { r with
      timeZone := negativeFraction
      timeZoneName := fun _ => some (lit "Z") } previousSecond = some .zero := by
  simp only [DateParse.displayed]
  decide +kernel

theorem labelMismatch (r : Realm) :
    DateParse.displayed { r with
      timeZone := negativeFraction
      timeZoneName := fun _ => none } previousSecond = none := by
  simp only [DateParse.displayed]
  decide +kernel

theorem utcEpoch (r : Realm) :
    DateParse.displayed r (lit "Thu, 01 Jan 1970 00:00:00 GMT") = some .zero := by
  have shape : (lit "Thu, 01 Jan 1970 00:00:00 GMT").val[3]? == some 44 := by decide +kernel
  simp only [DateParse.displayed,shape, ite_true]
  decide +kernel

/-- GetNamedTimeZoneOffsetNanoseconds returns an integer. Only the UTCOffset
string grammar supplies a 24-hour bound. -/
def plusDay : Ecma262.TimeZone.System :=
  Checks.TimeZone.system (Ecma262.TimeZone.fixedRules 86400000000000)

def expanded := lit "+275760-09-14T00:00"
def fields : DateParse.Fields := { year := 275760, month := 9, day := 14, offset := none }

theorem localOnly : DateParse.readISO (expanded.val.map Fin.val) = some fields := by decide +kernel

theorem lastWall : fields.wall = some 8640000086400000 := by decide +kernel

theorem validInstant :
    Date.timeClip (TimeZone.utc plusDay (.ofInt 8640000086400000)) =
      .ofInt 8640000000000000 := by decide +kernel

theorem accepted (r : Realm) :
    DateParse.parse {r with timeZone := plusDay} expanded = .ofInt 8640000000000000 := by
  simp only [DateParse.parse, localOnly]
  decide +kernel

theorem upperLimitAfterUTC (r : Realm) :
    DateParse.parse {r with timeZone := plusDay, dateFallback := fun _ => some ⟨0, by decide⟩}
      (lit "+275760-09-14T00:00:00.001") = .nan := by
  have hi : DateParse.readISO ((lit "+275760-09-14T00:00:00.001").val.map Fin.val) =
      some {fields with ms := 1} := by decide +kernel
  simp only [DateParse.parse,hi]
  decide +kernel

theorem namedOffsetRender : LocalDateFn.dateUnits plusDay .zero none =
    (lit "Fri Jan 02 1970 00:00:00 GMT+0000").val := by decide +kernel

theorem namedOffsetParse (r : Realm) :
    DateParse.displayed {r with timeZone := plusDay, timeZoneName := fun _ => none}
      (lit "Fri Jan 02 1970 00:00:00 GMT+0000") = some .zero := by
  simp only [DateParse.displayed]
  decide +kernel

theorem repeatedHourEarlier (r : Realm) :
    DateParse.displayed {r with timeZone := Checks.TimeZone.system Checks.TimeZone.autumn,
                                timeZoneName := fun _ => none}
      (lit "Sun Nov 05 2017 01:30:00 GMT-0400") = some (.ofInt 1509859800000) := by
  simp only [DateParse.displayed]
  decide +kernel

theorem repeatedHourLater (r : Realm) :
    DateParse.displayed {r with timeZone := Checks.TimeZone.system Checks.TimeZone.autumn,
                                timeZoneName := fun _ => none}
      (lit "Sun Nov 05 2017 01:30:00 GMT-0500") = some (.ofInt 1509863400000) := by
  simp only [DateParse.displayed]
  decide +kernel

theorem acosZeroInterval (policy : MathPolicy) :
    let result := policy.resolve (.unary .acos .zero)
    Math.negative result = false ∧ (Math.constant .pi).lessThan result = some false := by
  apply policy.resolve_allowed (.unary .acos .zero) (req := .function .acos .zero)
  decide +kernel

theorem excludesNegativeZero : ¬ (MathInput.unary .acos .zero).allowed .negZero := by
  simp [MathInput.allowed, Math.negative, Number.negZero]

theorem asinUpperEndpoint :
    (MathInput.unary .asin .one).allowed (.finite false 0x3ff921fb54442d18) ∧
    ¬ (MathInput.unary .asin .one).allowed (.finite false 0x3ff921fb54442d19) := by
  unfold MathInput.allowed
  decide +kernel

theorem atanLowerEndpoint :
    (MathInput.unary .atan (.inf true)).allowed (.finite true 0x3ff921fb54442d18) ∧
    ¬ (MathInput.unary .atan (.inf true)).allowed (.finite true 0x3ff921fb54442d19) := by
  unfold MathInput.allowed
  decide +kernel

theorem atan2UpperEndpoint :
    (MathInput.atan2 .zero .negZero).allowed (Math.constant .pi) ∧
    ¬ (MathInput.atan2 .zero .negZero).allowed (.finite false 0x400921fb54442d19) := by
  unfold MathInput.allowed
  decide +kernel

/-- Range and distinctness alone permit streams that are eventually
constant in every realm, regardless of random sampling. -/
def oneSpike : Math.RandomStreams Nat where
  stream := fun r i => if r = i then .finite false 1 else .zero
  range := by intro r i; split <;> decide +kernel
  distinct := by
    intro r s h
    refine ⟨r, ?_⟩
    simp only [ite_eq_right h.symm]
    decide +kernel

theorem constantTail (r i : Nat) (h : r < i) : oneSpike.stream r i = .zero :=
  ite_eq_right (Nat.ne_of_lt h)

end Checks.NumericAudit
