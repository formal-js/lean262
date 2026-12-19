module

public import Ecma262.TimeZone

@[expose] public section

namespace Ecma262.Runtime

inductive LocaleDateStyle where
  | date | time | dateTime
  deriving DecidableEq, Repr

inductive LocaleFormatMethod where
  | number | bigint | date (style : LocaleDateStyle)
  deriving DecidableEq, Repr

/-- The non-ECMA-402 text explicitly permits decimal ToString. Otherwise
the implementation supplies the current locale's representation relation
and a rendering belonging to it. No injectivity, round-trip parsing, or
particular digit set is prescribed. This permits, for example, a shared
spelling of positive and negative zero. -/
inductive LocaleNotation (α : Type) where
  | decimal
  | localized (represents : α → JSString → Prop)
      (render : (x : α) → {s : JSString // represents x s})

/-- The local timestamp is not clipped to the UTC time-value interval.
The zone identifier and the optional implementation-defined display name
are distinct. NaN carries no instant or corresponding offset. -/
inductive LocaleDateInput where
  | invalid (zone : JSString)
  | instant (utc : Date.Time) (localMilliseconds offsetNanoseconds : Int)
      (zone : JSString) (zoneName : Option JSString)

/-- An implementation's current locale, alongside its String operations
and list separator. The draft delegates the contents of all three Date
strings, including the spelling for an invalid Date. None of these
operations receives the two argument positions reserved for ECMA-402. -/
structure LocaleFormatPolicy where
  number : LocaleNotation Number := .decimal
  bigint : LocaleNotation Int := .decimal
  date : LocaleDateStyle → LocaleDateInput → JSString

end Ecma262.Runtime
