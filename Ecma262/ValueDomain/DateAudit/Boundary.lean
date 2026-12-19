module

public import Ecma262.TimeZone

@[expose] public section

namespace Ecma262.ValueDomain.DateAudit.Boundary
open TimeZone
set_option exponentiation.threshold 2200
set_option maxRecDepth 8192

/-- A backward transition 30 minutes after the earliest epoch. Before
the cut the local clock is two hours ahead, then it coincides with UTC. -/
def crossing := transitionRules (minEpochNanoseconds + 1800000000000) 7200000000000 0

def fields : ISODateTime :=
  ⟨-271821,⟨4,by decide⟩,⟨20,by decide⟩,1,0,0,0,0,0⟩

def reading : Number := .ofInt (-8639999996400000)

theorem raw_and_bounded :
    wallNanoseconds reading = fields.wall ∧
    crossing.instants fields.wall =
      [minEpochNanoseconds - 3600000000000,minEpochNanoseconds + 3600000000000] ∧
    (getNamedTimeZoneEpochNanoseconds crossing.toZone fields).map Subtype.val =
      [minEpochNanoseconds + 3600000000000] := by decide +kernel

theorem earliest_in_range :
    (disambiguatedInstant? crossing reading (by decide +kernel)).map Subtype.val =
      some (minEpochNanoseconds + 3600000000000) ∧
    crossing.offset (minEpochNanoseconds - 3600000000000) = 7200000000000 ∧
    crossing.offset (minEpochNanoseconds + 3600000000000) = 0 := by decide +kernel

end Ecma262.ValueDomain.DateAudit.Boundary
