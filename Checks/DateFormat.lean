import Ecma262.ValueDomain.DateAudit.Format

namespace Checks.DateFormat
open Ecma262 Ecma262.Runtime Ecma262.ValueDomain.DateAudit.Format
set_option exponentiation.threshold 2200
set_option maxRecDepth 8192

example : Shape (points (lit "1970")) {year := 1970} :=
  (recognized _ _).mp (by decide +kernel)

example : Shape (points (lit "1970-05T16:01:29.004"))
    {year := 1970,month := 5,hour := 16,minute := 1,second := 29,ms := 4,offset := none} :=
  (recognized _ _).mp (by decide +kernel)

example : Valid (points (lit "-000001-01-01T23:59-03:30"))
    {year := -1,hour := 23,minute := 59,offset := some (-12600000)} :=
  (valid_iff _ _).mpr (by decide +kernel)

example : ∀ f, ¬ Shape (points (lit "+000000-10-01T23:59.990")) f :=
  (fallback_iff _).mp (by decide +kernel)

example (r : Realm) : DateParse.parse r (lit "-000000") = .nan := by
  apply reject_range r (f := {year := 0,validYear := false})
  · exact (recognized _ _).mp (by decide +kernel)
  · simp [InBounds]

example (r : Realm) : DateParse.parse r (lit "0000-01-31T24:00:00.001Z") = .nan := by
  apply reject_range r (f := {year := 0,day := 31,hour := 24,ms := 1})
  · exact (recognized _ _).mp (by decide +kernel)
  · simp [InBounds]

example (r : Realm) : DateParse.parse r (lit "+275760-09-13T00:00:00.001Z") = .nan := by
  have valid : Valid (points (lit "+275760-09-13T00:00:00.001Z"))
      {year := 275760,month := 9,day := 13,ms := 1} := (valid_iff _ _).mpr (by decide +kernel)
  exact reject_instant r valid (d := 0) rfl (by change 8640000000000000 < 8640000000000001;decide)

example (r : Realm) : DateParse.parse r (lit "-271821-04-19T23:30:00-00:30") =
    Number.ofInt (-8640000000000000) := by
  have valid : Valid (points (lit "-271821-04-19T23:30:00-00:30"))
      {year := -271821,month := 4,day := 19,hour := 23,minute := 30,offset := some (-1800000)} :=
    (valid_iff _ _).mpr (by decide +kernel)
  apply (parse_shape r valid.1 _).mpr
  have h := Resolution.explicit (sys := r.timeZone) valid.2 (d := -1800000) rfl
    (by change 8640000000000000 ≤ 8640000000000000;decide)
  exact h

end Checks.DateFormat
