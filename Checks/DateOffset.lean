import Ecma262.ValueDomain.DateAudit.Offset

namespace Checks.DateOffset
open Ecma262 Ecma262.Grammar Ecma262.Grammar.StringNumeric
open Ecma262.ValueDomain.DateAudit.Offset Ecma262.TimeZone Ecma262.Runtime

example (choice : NumericText.Choice) (s : JSString) (n : Int)
    (d : RuntimeParse .UTCOffset s) :
    Steps choice (root d) n ↔ parseTimeZoneOffsetString s = some n :=
  agrees choice d n

example (choice : NumericText.Choice) :
    ∃ d : RuntimeParse .UTCOffset (lit "-23:59:59.999999999"),
      Steps choice (root d) (-86399999999999) :=
  (parseTimeZoneOffsetString_iff choice _ _).mp (by decide +kernel)

example (choice : NumericText.Choice) :
    ∃ d : RuntimeParse .UTCOffset (lit "+000000,00001"), Steps choice (root d) 10000 :=
  (parseTimeZoneOffsetString_iff choice _ _).mp (by decide +kernel)

/-- UTCOffset ::: ASCIISign Hour, and the HourSubcomponents production
with only minutes, without a separator. -/
example (choice : NumericText.Choice) :
    ∃ d : RuntimeParse .UTCOffset (lit "+01"), Steps choice (root d) 3600000000000 :=
  (parseTimeZoneOffsetString_iff choice _ _).mp (by decide +kernel)

example (choice : NumericText.Choice) :
    ∃ d : RuntimeParse .UTCOffset (lit "-0130"), Steps choice (root d) (-5400000000000) :=
  (parseTimeZoneOffsetString_iff choice _ _).mp (by decide +kernel)

example (choice : NumericText.Choice) :
    ∃ d : RuntimeParse .UTCOffset (lit "-00"), Steps choice (root d) 0 :=
  (parseTimeZoneOffsetString_iff choice _ _).mp (by decide +kernel)

example : ¬ Nonempty (RuntimeParse .UTCOffset (lit "+01:0203")) :=
  (no_result_iff _).mp (by decide +kernel)

example : ¬ Nonempty (RuntimeParse .UTCOffset (lit "+0102:03")) :=
  (no_result_iff _).mp (by decide +kernel)

example : ¬ Nonempty (RuntimeParse .UTCOffset (lit "+21:41.999")) :=
  (no_result_iff _).mp (by decide +kernel)

example : ¬ Nonempty (RuntimeParse .UTCOffset (lit "+12:30:00.1234567890")) :=
  (no_result_iff _).mp (by decide +kernel)

example : ¬ Nonempty (RuntimeParse .UTCOffset ⟨[43,48,48,0xd800],by decide⟩) :=
  (no_result_iff _).mp (by decide +kernel)

example : ¬ Nonempty (RuntimeParse .UTCOffset ⟨[43,48,48,0xd835,0xdfce],by decide⟩) :=
  (no_result_iff _).mp (by decide +kernel)

end Checks.DateOffset
