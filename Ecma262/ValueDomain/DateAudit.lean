module

public import Ecma262.ValueDomain.DateAudit.Boundary
public import Ecma262.ValueDomain.DateAudit.Search
public import Ecma262.ValueDomain.DateAudit.Wall

@[expose] public section

namespace Ecma262.ValueDomain.DateAudit
open TimeZone

/-- Truncation of a signed nanosecond offset towards zero is an exact
real quotient followed by truncation, including submillisecond offsets. -/
theorem offset (ns : Int) :
    offsetMilliseconds ns = (Real.divide (Real.ofInt ns) (Real.ofInt nanosecondsPerMillisecond)
        (Real.ofInt_nonzero (by decide))).truncate :=
  (Real.rational_truncate (by decide) (Real.divide_mul ..)).symm

def epochOf (t : Date.Time) : EpochNanoseconds :=
  ⟨t.val * nanosecondsPerMillisecond,by
    have := t.property
    rw [show minEpochNanoseconds = -8640000000000000000000 by decide,
      show maxEpochNanoseconds = 8640000000000000000000 by decide]
    unfold nanosecondsPerMillisecond
    omega⟩

theorem local_time (sys : System) (t : Date.Time) :
    let zone := systemTimeZoneIdentifier sys
    let ns := match parseTimeZoneOffsetString zone with
      | some offset => offset
      | none => getNamedTimeZoneOffsetNanoseconds (sys.database.rules zone).toZone (epochOf t)
    localTime sys (.ofInt t.val) = (Number.ofInt t.val).add (.ofInt (offsetMilliseconds ns)) := by
  dsimp only [localTime,localOffsetNanoseconds]
  rw [wall_of_integral _ (Date.time_exact t).2.1,(Date.time_exact t).2.2]
  rfl

theorem local_integral (sys : System) (t : Date.Time)
    (finite : (localTime sys (.ofInt t.val)).isFinite) :
    (localTime sys (.ofInt t.val)).isIntegral := rounded_add _ _ finite

/-- The exact domain of the named-zone UTC lookup. The certificate
of absence rules out *all* preceding integral Numbers, including those
that lie outside the TimeClip range. -/
theorem named_none_iff {sys : System} {t : Number} (f : t.isFinite)
    (named : parseTimeZoneOffsetString (systemTimeZoneIdentifier sys) = none) :
    let z := sys.database.rules (systemTimeZoneIdentifier sys)
    utc? sys t = none ↔
      t.isIntegral = false ∨ Matches z.toZone t = [] ∧ ∀ i, ¬ Earlier z.toZone t i := by
  rw [utc_named sys t f named]
  cases h : t.isIntegral
  · simp
  simp only [ite_true,Bool.true_eq_false,false_or,Option.map_eq_none_iff,
    disambiguate_none,possible_fields _ _ h,Matches,earlier_iff f]

end Ecma262.ValueDomain.DateAudit
