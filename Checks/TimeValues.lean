import Ecma262.TimeValues

namespace Checks.TimeValues
open Ecma262 Ecma262.Date Ecma262.Runtime

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 2200

def earliest : Time := midnight (-100000000) (by decide)
def latest : Time := midnight 100000000 (by decide)
def before : Time := ⟨-1,by decide⟩

theorem finite_endpoints :
    yearFromTime earliest = -271821 ∧ monthFromTime earliest = 3 ∧ dateFromTime earliest = 20 ∧
    yearFromTime latest = 275760 ∧ monthFromTime latest = 8 ∧ dateFromTime latest = 13 := by
  have lower := (calendar_iff earliest (-271821) 3 20 (by decide)).mp (by decide)
  have upper := (calendar_iff latest 275760 8 13 (by decide)).mp (by decide)
  exact ⟨lower.1,lower.2.1,lower.2.2,upper⟩

theorem before_epoch :
    yearFromTime before = 1969 ∧ monthFromTime before = 11 ∧ dateFromTime before = 31 ∧
    hourFromTime before = 23 ∧ minuteFromTime before = 59 ∧ secondFromTime before = 59 ∧
    millisecondFromTime before = 999 :=
  (instant_iff before 1969 11 31 23 59 59 999 (by decide)).mp (by decide)

theorem no_year_zero_gap :
    civilDay 0 0 1 = civilDay (-1) 11 31 + 1 ∧
    civilDay 0 2 1 = civilDay 0 1 29 + 1 ∧
    civilDay 1 0 1 = civilDay 0 0 1 + 366 := by decide

theorem february_centuries :
    monthLength (-400) 1 = 29 ∧ monthLength (-100) 1 = 28 ∧ monthLength 0 1 = 29 ∧
    monthLength 1900 1 = 28 ∧ monthLength 2000 1 = 29 ∧ monthLength 2100 1 = 28 := by decide

/-- Month balancing across January in either direction stays distinct from
the 0–99 year adjustment performed by MakeFullYear. -/
theorem balancing :
    makeDay (.ofInt 1970) (.ofInt (-1)) (.ofInt 31) = .ofInt (-1) ∧
    makeDay (.ofInt 1969) (.ofInt 12) .one = .zero ∧
    makeDay (.ofInt 0) .zero .one = .ofInt (civilDay 0 0 1) ∧
    makeFullYear (.ofInt 0) = .ofInt 1900 := by decide

theorem clipped_bounds :
    timeClip (.ofInt earliest.val) = .ofInt earliest.val ∧
    timeClip (.ofInt latest.val) = .ofInt latest.val ∧
    timeClip (.ofInt (earliest.val - 1)) = .nan ∧
    timeClip (.ofInt (latest.val + 1)) = .nan :=
  ⟨time_fixed earliest,time_fixed latest,by decide,by decide⟩

theorem clipped_nonfinite :
    timeClip .nan = .nan ∧ timeClip (.inf true) = .nan ∧ timeClip (.inf false) = .nan := by
  exact ⟨rfl,rfl,rfl⟩

theorem signed_zero :
    timeClip .negZero = .zero ∧ ¬isTimeValue .negZero ∧
    timeClip (.finite true 0x3fe0000000000000) = .zero ∧
    timeClip (.finite true 0x3ff8000000000000) = .ofInt (-1) := by
  exact ⟨by decide,by simp [isTimeValue,Number.negZero],by decide,by decide⟩

theorem partial_year :
    yearFromTime earliest = -271821 ∧ ¬isTimeValue (timeFromYear (-271821)) ∧
    isTimeValue (timeFromYear (-271820)) ∧ isTimeValue (timeFromYear 275760) ∧
    ¬isTimeValue (timeFromYear 275761) :=
  ⟨finite_endpoints.1,by simp [timeFromYear_domain],by simp [timeFromYear_domain],
    by simp [timeFromYear_domain],by simp [timeFromYear_domain]⟩

theorem minimum_month :
    (¬∃ t : Time, yearFromTime t = -271821 ∧ monthFromTime t = 3 ∧ dateFromTime t = 1) ∧
    makeDay (.ofInt (-271821)) (.ofInt 3) (.ofInt 20) = .nan ∧
    makeDay (.ofInt (-271821)) (.ofInt 4) .one = .ofInt (-99999989) := by
  exact ⟨fun h => (by decide : ¬(dayFromYear (-271821) + monthStart (-271821) 3).natAbs ≤
    100000000) ((first_available _ _).mpr h),by decide,by decide⟩

theorem runtime_boundaries (δ : Dispatch) (h : Heap) :
    Runs δ h (DateFn.getUTC (.ofInt earliest.val) DateFn.Parts.date) h
      (.ok (.number (.ofInt 20))) ∧
    Runs δ h (DateFn.getUTC (.ofInt latest.val) DateFn.Parts.year) h
      (.ok (.number (.ofInt 275760))) := by
  have start : (DateFn.parts earliest).date = 20 := finite_endpoints.2.2.1
  have stop : (DateFn.parts latest).year = 275760 := finite_endpoints.2.2.2.1
  exact ⟨by simpa only [start] using runtime_utc δ h earliest DateFn.Parts.date,
    by simpa only [stop] using runtime_utc δ h latest DateFn.Parts.year⟩

end Checks.TimeValues
