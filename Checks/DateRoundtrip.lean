import Ecma262.ValueDomain.DateAudit.Roundtrip
import Checks.TimeZone

namespace Checks.DateRoundtrip
open Ecma262 Ecma262.Runtime Ecma262.ValueDomain.DateAudit.Roundtrip
set_option exponentiation.threshold 2200
set_option maxRecDepth 8192

example (δ : Dispatch) (h : Heap) (r : Realm) (t : Date.Time) {o : ObjectId} {c : Cell}
    (live : h.objects o = some c) (slot : c.dateValue = some (Number.ofInt t.val))
    (whole : Date.millisecondFromTime t = 0) (utc : r.timeZone = TimeZone.utcOnly)
    (name : r.timeZoneName (.ofInt t.val) = none) :
    Runs δ h (dateMethod r .valueOf (.object o) []) h (.ok (.number (.ofInt t.val))) ∧
    ParsesBack δ h r t (localDateMethod r .toString (.object o) []) ∧
    ParsesBack δ h r t (dateMethod r .toUTCString (.object o) []) ∧
    ParsesBack δ h r t (dateMethod r .toISOString (.object o) []) := by
  have zero : delta r.timeZone t = 0 := by rw [utc];rfl
  exact expressions δ h r t live slot whole (by rw [zero];decide)
    (.inl (precise_minute _ _ (by rw [zero];decide))) (by simp [name])

example (δ : Dispatch) (h : Heap) (r : Realm) (t : Date.Time) {o : ObjectId} {c : Cell}
    (live : h.objects o = some c) (slot : c.dateValue = some (Number.ofInt t.val)) :
    ParsesBack δ h r t (dateMethod r .toISOString (.object o) []) :=
  iso δ h r t live slot

/-- Synthetic backward transition across the epoch. Only seconds
change in the offset, so the two UTC instants have the same local
rendering, including its GMT+0000 suffix. -/
def collision : TimeZone.System := Checks.TimeZone.system (TimeZone.transitionRules 0 30000000000 0)
def earlier : Date.Time := ⟨-30000,by decide⟩
def later : Date.Time := ⟨0,by decide⟩
def noName (_ : Number) : Option JSString := none

theorem collision_text :
    Date.millisecondFromTime earlier = 0 ∧ Date.millisecondFromTime later = 0 ∧
    localUnits collision noName earlier = literalUnits "Thu Jan 01 1970 00:00:00 GMT+0000" ∧
    localUnits collision noName earlier = localUnits collision noName later ∧
    DateParse.displayedLocal collision noName (localUnits collision noName earlier) 0 0 false =
      some (.ofInt later.val) := by decide +kernel

example (parse : Units → Number) :
    ¬ (parse (localUnits collision noName earlier) = .ofInt earlier.val ∧
       parse (localUnits collision noName later) = .ofInt later.val) :=
  irrecoverable collision noName earlier later (by decide) collision_text.2.2.2.1 parse

end Checks.DateRoundtrip
