import Ecma262.Runtime.DateAudit.Conformance
import Ecma262.ValueDomain.DateAudit
import Ecma262.Runtime.DateAudit
import Checks.TimeZone

namespace Checks.DateAudit
open Ecma262 Ecma262.ValueDomain Ecma262.ValueDomain.DateAudit
open TimeZone
set_option exponentiation.threshold 2200
set_option maxRecDepth 8192

/-- The exact month quotient is 2^53 + 1. Binary64 conversion before
adding the year rounds this to the even neighbor, making year 0. -/
example :
    let y := -(2: Int)^53
    let m := 12*(2: Int)^53+16
    y + m/12 = 1 ∧ balancedYear y m = .zero ∧
    Date.makeDay (.ofInt y) (.ofInt m) .one = .ofInt (Date.civilDay 0 4 1) ∧
    Date.civilDay 0 4 1 ≠ Date.civilDay 1 4 1 := by decide +kernel

example :
    Date.makeTime (.finite false 0x7fefffffffffffff) (.finite true 0x7fefffffffffffff)
      .zero .zero = .nan ∧
    Date.makeDate .negZero .negZero = .negZero ∧
    Date.makeFullYear (.finite true 0x3fe0000000000000) = .ofInt 1900 := by decide +kernel

example (ms : Int) : (fields ms).wall = ms * nanosecondsPerMillisecond := wall_exact ms

example (f : ISODateTime) :
    getUTCEpochNanoseconds f =
      if (firstDay f).natAbs > 100000000 then none else epochCount? f.wall := getUTC f

/-- The lower endpoint is in epoch range. The default named algorithm's
first-of-month assertion is nevertheless unavailable. -/
example :
    let f := fields (-8640000000000000)
    defaultNamedTimeZoneEpochNanoseconds f = none ∧
    (getNamedTimeZoneEpochNanoseconds (fixedRules 0).toZone f).map Subtype.val =
      [minEpochNanoseconds] := by decide +kernel

example :
    let f := fields 8640000000000000
    (getUTCEpochNanoseconds f).map Subtype.val = some maxEpochNanoseconds ∧
    getUTCEpochNanoseconds { f with nanosecond := 1 } = none := by decide +kernel

example :
    let i := (disambiguatedInstant? Boundary.crossing Boundary.reading (by decide +kernel))
    i.map Subtype.val = some (minEpochNanoseconds + 3600000000000) :=
  Boundary.earliest_in_range.1

example {z : Rules} {t : Number} (f : t.isFinite) (h : t.isIntegral) (i : EpochNanoseconds) :
    disambiguatedInstant? z t f = some i ↔ Selection z.toZone t i := selection_iff f h i

open Search

example (a b : Int) : latest a b = lastIntegral a b := latest_eq a b

/-- A descending search would need 2^50 probes in these cases. -/
example : get (latest (2^200) (2^200+2^50)) = some (2^200) := by decide +kernel
example : get (latest (2^200+1) (2^200+2^50)) = none := by decide +kernel
example : get (latest (-(2^200+2^50)) (-(2^200+1))) = none := by decide +kernel
example : get (latest (-(2^200+2^50)) (-(2^200-1))) = some (-(2^200)) := by decide +kernel

example : get (latest (2^1024) (2^1025)) = none := by decide +kernel
example : get (latest (-(2^1025)) (-(2^1024))) = none := by decide +kernel
example : get (latest 0 (2^1025)) = some ((2^53-1)*2^971) := by decide +kernel

/-- The admissible interval for this abstract offset contains a single
binary64 wall reading. Its epoch is zero despite a search upper bound
8,640,000,000,000,000 milliseconds later. -/
example : (disambiguatedInstant? (fixedRules (2^200 * nanosecondsPerMillisecond))
    (.ofInt (2^202)) (by decide +kernel)).map Subtype.val = some 0 := by decide +kernel

end Checks.DateAudit

namespace Checks.DateAudit.Prototype
open Ecma262 Ecma262.Runtime Ecma262.Runtime.DateAudit

set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {initial r : Realm} {h final : Heap} {opts : ScriptSyntax.Options}
  {policy : Option Sort.Policy} {host : Host} {fn o : ObjectId} {c : Cell}
  {args : List Value} {recv : Value} {out : Outcome Value}

local notation "dispatch" => ecmaDispatch initial opts host policy

def east : TimeZone.System :=
  .configured TimeZone.utcDatabase (lit "+01:00") (.inl (by decide +kernel))

/-- With a NaN receiver the default time is *wall* time zero. The offset
is subtracted once, never pre-applied to the missing date. -/
theorem reset_local (link : Linked r h (.zone (.set .fullYear)) fn)
    (tz : r.timeZone = east) (live : h.objects o = some c) (invalid : c.dateValue = some .nan) :
    Runs dispatch h (call (.object fn) (.object o) [.number (.ofInt 1970)]) final out ↔
    final = h.set o {c with dateValue := some (.ofInt (-3600000))} ∧
      out = .ok (.number (.ofInt (-3600000))) := by
  rw [Linked.numeric_set (localMode := true) (field := .fullYear) link live invalid]
  have value : update r .nan true .fullYear ⟨Number.ofInt 1970,none,none,none⟩ =
      .change (.ofInt (-3600000)) := by
    simp only [Runtime.DateAudit.update,baseParts,Number.isNaN,ite_true,tz]
    have wall : DateFn.replaceField (LocalDateFn.parts 0) .fullYear
        ⟨.ofInt 1970,none,none,none⟩ = .zero := by decide +kernel
    have utc : TimeZone.utc? east .zero = some (.ofInt (-3600000)) := by decide +kernel
    rw [wall,utc]
    rfl
  rw [value]
  have clipped : Date.timeClip (Number.ofInt (-3600000)) = Number.ofInt (-3600000) := by decide +kernel
  simp only [clipped]

theorem reset_utc (link : Linked r h (.standard (.setUTC .fullYear)) fn)
    (live : h.objects o = some c) (invalid : c.dateValue = some .nan) :
    Runs dispatch h (call (.object fn) (.object o) [.number (.ofInt 1970)]) final out ↔
    final = h.set o {c with dateValue := some .zero} ∧ out = .ok (.number .zero) := by
  rw [Linked.numeric_set (localMode := false) (field := .fullYear) link live invalid]
  have day : DateFn.timeValue .zero = some ⟨0,by decide⟩ := by decide +kernel
  have wall : DateFn.replaceField (DateFn.parts ⟨0,by decide⟩) .fullYear
        ⟨.ofInt 1970,none,none,none⟩ = .zero := by decide +kernel
  simp [Runtime.DateAudit.update,Number.isNaN,day,wall]
  rw [show Date.timeClip .zero = .zero by decide +kernel]

theorem converts_fourth (link : Linked r h (.zone (.set .hours)) fn)
    (live : h.objects o = some c) (invalid : c.dateValue = some .nan) (s : SymbolId) :
    Runs dispatch h (call (.object fn) (.object o)
      [.number .one,.number .zero,.number .zero,.symbol s]) final out ↔
      ∃ id, h.objects id = none ∧
        final = h.set id (errorCell (r.errorProto (.native .typeError))) ∧
        out = .error (.thrown (.object id)) := by
  apply link.fault
  intro m ans
  rw [← operational]
  change Runs _ _ (Program.bind (DateFn.requireDate _) _) _ _ ↔ _
  change ReferenceRecords.run _ (Program.bind _ _) _ _ _ ↔ _
  rw [ReferenceRecords.run_bind,run_verify,snapshot (h := WeakConstructors.enter h r fn) live invalid]
  exact EnvironmentRecords.finish_iff

theorem lower_bound (link : Linked r h (.zone (.set .milliseconds)) fn)
    (tz : r.timeZone = TimeZone.utcOnly) (live : h.objects o = some c)
    (slot : c.dateValue = some (.ofInt (-8640000000000000))) :
    ¬ Runs dispatch h (call (.object fn) (.object o) [.number (.ofInt (-1))]) final out := by
  rw [Linked.numeric_set (localMode := true) (field := .milliseconds) link live slot]
  have value : update r (.ofInt (-8640000000000000)) true .milliseconds
      ⟨.ofInt (-1),none,none,none⟩ = .missing := by
    have wall : DateFn.replaceField (baseParts r (.ofInt (-8640000000000000))) .milliseconds
        ⟨.ofInt (-1),none,none,none⟩ = .ofInt (-8640000000000001) := by
      unfold baseParts
      rw [tz]
      decide +kernel
    have before : TimeZone.utc? TimeZone.utcOnly (.ofInt (-8640000000000001)) = none :=
      by decide +kernel
    unfold Runtime.DateAudit.update
    simp only [wall,tz,before]
    rfl
  rw [value]
  exact id

theorem generic_hint (obj : ObjectId) :
    primitive dispatch (.object obj) (.string (lit "default")) =
      primitive dispatch (.object obj) (.string (lit "string")) := rfl

theorem proto_no_slot (installed : Installed r h a b d) :
    Runs dispatch h (Program.bind (get r.dateProto (key "setTime"))
      (fun f => call f (.object r.dateProto) args)) final out ↔
      ∃ id, h.objects id = none ∧
        final = h.set id (errorCell (r.errorProto (.native .typeError))) ∧
        out = .error (.thrown (.object id)) :=
  installed.prototype_rejects (op := .standard .setTime) True.intro (by decide) (by decide)

end Checks.DateAudit.Prototype

namespace Checks.DateAudit.Domain
open Ecma262 Ecma262.Runtime Ecma262.Runtime.DateAudit

set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- This deliberately non-geographic database satisfies the bare shape
and inverse laws on named zones. Its offset is not a conforming input. -/
def huge : Ecma262.TimeZone.System :=
  Checks.TimeZone.system (TimeZone.fixedRules (2^1024 * TimeZone.nanosecondsPerMillisecond))

theorem overflow : TimeZone.localTime huge .zero = .inf false := by decide +kernel

theorem huge_invalid : ¬ Admissible huge := by
  intro valid
  have ok := valid ⟨0,by decide⟩
  change (TimeZone.localTime huge .zero).isFinite at ok
  rw [overflow] at ok
  contradiction

theorem year_fallback (initial r : Realm) (opts : ScriptSyntax.Options)
    (host : Host) (policy : Option Sort.Policy) (h : Heap) (o fn : ObjectId) (c : Cell)
    (link : Linked r h (.zone (.get .fullYear)) fn) (sys : r.timeZone = huge)
    (live : h.objects o = some c) (slot : c.dateValue = some .zero) :
    Runs (ecmaDispatch initial opts host policy) h (call (.object fn) (.object o) [])
      h (.ok (.number (.ofInt 1970))) := by
  rw [link.normal_iff]
  refine ⟨WeakConstructors.enter h r fn,?_,rfl⟩
  rw [action,snapshot (h := WeakConstructors.enter h r fn) live slot,zoneEffect,localResult]
  simp only [LocalDateFn.localParts,sys,overflow]
  have year : DateFn.fieldValue (LocalDateFn.parts (Number.inf false).intForBits)
      .fullYear = 1970 := by decide +kernel
  rw [year]
  exact ⟨rfl,rfl⟩

example : Admissible Checks.DateAudit.Prototype.east := by
  apply Admissible.offset
  decide +kernel

example : Admissible TimeZone.utcOnly := Admissible.utc

theorem excluded (r : Realm) (tz : r.timeZone = huge) : ¬Conformance.DateHost r := by
  intro h
  have safe := (host_iff.mp h).1
  rw [tz] at safe
  exact huge_invalid safe

end Checks.DateAudit.Domain
