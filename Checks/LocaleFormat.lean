import Ecma262.Runtime.LocaleFormat

namespace Checks.LocaleFormat
open Ecma262 Ecma262.Runtime Ecma262.Runtime.LocaleFormat

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 2200

variable (r : Realm) (δ : Dispatch) (h : Heap) (args : List Value)
  (style : LocaleDateStyle) (obj : ObjectId)

theorem reserved (op : LocaleFormatMethod) (v : Value) :
    localeFormatMethod r op v args = localeFormatMethod r op v [] := rfl

theorem wrong_primitive :
    localeFormatMethod r .number (.bigint 1) args = .raise .typeError ∧
    localeFormatMethod r .bigint (.number .one) args = .raise .typeError ∧
    localeFormatMethod r (.date style) (.number .zero) args = .raise .typeError := ⟨rfl,rfl,rfl⟩

def ordinary : Cell := {base := Ordinary.create none}

theorem no_internal_slot (absent : h.objects obj = some ordinary) :
    Runs δ h (localeFormatMethod r .number (.object obj) args) h (.error (.fault .typeError)) ∧
    Runs δ h (localeFormatMethod r .bigint (.object obj) args) h (.error (.fault .typeError)) ∧
    Runs δ h (localeFormatMethod r (.date style) (.object obj) args) h (.error (.fault .typeError)) :=
  ⟨.step (.read absent) .done,.step (.read absent) .done,.step (.read absent) .done⟩

theorem decimal_number (n : Number) (s : JSString) (repr : n.ToString decimal s) :
    Runs δ h (localeFormatMethod
      {r with localeFormatPolicy := {r.localeFormatPolicy with number := .decimal}}
      .number (.number n) args) h (.ok (.string s)) :=
  .step (.format repr) .done

theorem decimal_bigint (z : Int) (s : JSString) (repr : BigInt.ToString z decimal s) :
    Runs δ h (localeFormatMethod
      {r with localeFormatPolicy := {r.localeFormatPolicy with bigint := .decimal}}
      .bigint (.bigint z) args) h (.ok (.string s)) :=
  .step (.bigText repr) .done

/-- The formatters see the primitive slot directly. In particular the
Number input remains a binary64 value, including NaN and signed zero,
and the BigInt input does not pass through Number. -/
theorem boxed_number (n : Number) (represents : Number → JSString → Prop)
    (render : (x : Number) → {s : JSString // represents x s})
    (live : h.objects obj = some {ordinary with primitive := some (.number n)}) :
    ∃ s, represents n s ∧ Runs δ h (localeFormatMethod
      {r with localeFormatPolicy := {r.localeFormatPolicy with number := .localized represents render}}
      .number (.object obj) args) h (.ok (.string s)) :=
  ⟨(render n).val,(render n).property,.step (.read live) .done⟩

theorem boxed_bigint (z : Int) (represents : Int → JSString → Prop)
    (render : (x : Int) → {s : JSString // represents x s})
    (live : h.objects obj = some {ordinary with primitive := some (.bigint z)}) :
    ∃ s, represents z s ∧ Runs δ h (localeFormatMethod
      {r with localeFormatPolicy := {r.localeFormatPolicy with bigint := .localized represents render}}
      .bigint (.object obj) args) h (.ok (.string s)) :=
  ⟨(render z).val,(render z).property,.step (.read live) .done⟩

theorem invalid_date (live : h.objects obj = some {ordinary with dateValue := some .nan}) :
    Runs δ h (localeFormatMethod r (.date style) (.object obj) args) h
      (.ok (.string (r.localeFormatPolicy.date style
        (.invalid (TimeZone.systemTimeZoneIdentifier r.timeZone))))) :=
  .step (.read live) .done

theorem finite_input (tv : Number) (instant : Date.Time)
    (finite : tv.isNaN = false) (valid : DateFn.timeValue tv = some instant) :
    Runs δ h (dateInput r tv) h (.ok (.instant instant (TimeZone.localTime r.timeZone tv).intForBits
      (TimeZone.localOffsetNanoseconds r.timeZone tv)
      (TimeZone.systemTimeZoneIdentifier r.timeZone) (r.timeZoneName tv))) := by
  simp only [dateInput,finite,Bool.false_eq_true,↓reduceIte,valid]
  exact .step .resolve .done

def east : TimeZone.System :=
  .configured TimeZone.utcDatabase (lit "+05:45") (.inl (by decide +kernel))

/-- The UTC endpoint is valid and the localized timestamp is greater
than the endpoint by 5 hours and 45 minutes. -/
theorem beyond_clip (live : h.objects obj =
    some {ordinary with dateValue := some (Number.ofInt 8640000000000000)}) :
    Runs δ h (localeFormatMethod {r with timeZone := east} (.date style) (.object obj) args) h
      (.ok (.string (r.localeFormatPolicy.date style
        (.instant ⟨8640000000000000,by decide⟩ 8640000020700000 20700000000000
          (lit "+05:45") (r.timeZoneName (Number.ofInt 8640000000000000)))))) := by
  have localTime : (TimeZone.localTime east (Number.ofInt 8640000000000000)).intForBits =
      8640000020700000 := by decide +kernel
  have offset : TimeZone.localOffsetNanoseconds east (Number.ofInt 8640000000000000) =
      20700000000000 := by decide +kernel
  rw [← localTime, ← offset]
  exact .step (.read live) (.step .resolve .done)

end Checks.LocaleFormat
