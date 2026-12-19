module

public import Ecma262.Runtime.DateAudit.Host
public import Ecma262.Runtime.Conformance
public import Ecma262.Runtime.RealmLayout

@[expose] public section

namespace Ecma262.Runtime.DateAudit
open Conformance RealmLayout ValueDomain
open ValueDomain.DateAudit.Roundtrip (delta)

variable {r : Realm}

theorem host_iff : DateHost r ↔ Admissible r.timeZone ∧ Fits r := by
  constructor
  · intro h
    refine ⟨fun t => ?_,h.string⟩
    have i := h.integral t
    generalize TimeZone.localTime r.timeZone (.ofInt t.val) = wall at i ⊢
    cases wall <;> first | contradiction | rfl
  · rintro ⟨safe,fits⟩
    exact ⟨fun t => (safe.inputs t).1,fits⟩

theorem small_offset (small : ∀ t, (delta r.timeZone t).natAbs < 86400000)
    (labels : ∀ t : Date.Time, 36 + (LocalDateFn.zoneName
      (r.timeZoneName (.ofInt t.val))).length < 2^53) : DateHost r :=
  host_iff.mpr ⟨Admissible.of_small small,Fits.of_small small labels⟩

/-- The layout with its stock UTC policy, at any allocation base.
The bound covers both endpoints of the Date domain. -/
theorem utc (p : Policies) (base : Nat) :
    DateHost (realm {p with timeZone := TimeZone.utcOnly,timeZoneName := fun _ => none} base) := by
  apply small_offset
  · intro t; change (0 : Int).natAbs < 86400000; decide
  · intro t; change 36 + 0 < (2 : Nat)^53; decide

theorem offset (id : TimeZone.parsesAsUTCOffset
    (TimeZone.systemTimeZoneIdentifier r.timeZone))
    (unnamed : r.timeZoneName = fun _ => none) : DateHost r := by
  apply small_offset (offset_small id)
  intro t; rw [unnamed]; change 36 + 0 < (2 : Nat)^53; decide

end Ecma262.Runtime.DateAudit
