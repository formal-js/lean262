module

public import Ecma262.ValueDomain.DateAudit.Offset.Values

@[expose] public section

/-!
The syntax-directed operation ParseTimeZoneOffsetString (draft lines
34741–34804) on the generated runtime grammar, applied to the Parse Node
that ParseText(s, |UTCOffset|) returns for the decoded UTF-16 input. Each
! SnapToInteger reads the matched text with the StringNumericLiteral
relation under a completely arbitrary RoundMVResult policy.
-/

namespace Ecma262.ValueDomain.DateAudit.Offset
open Grammar Grammar.StringNumeric TimeZone NumericText

/-- The two HourSubcomponents productions. Only the second has seconds
and an optional TemporalDecimalFraction. -/
def SubSteps (choice : Choice) : Tail → Int → Prop
  | .hours, _ => False
  | .minutes _ m, n => ∃ minutes, Component choice m minutes ∧
      n = minutes * secondsPerMinute * nanosecondsPerSecond
  | .seconds _ m s f, n => ∃ minutes seconds, Component choice m minutes ∧
      Component choice s seconds ∧
      if f = [] then n = (minutes * secondsPerMinute + seconds) * nanosecondsPerSecond
      else ∃ nanoseconds, NanoComponent choice f nanoseconds ∧
        n = (minutes * secondsPerMinute + seconds) * nanosecondsPerSecond + nanoseconds

/-- The two UTCOffset productions. The sign test compares the text matched
by ASCIISign with *"-"*. With HourSubcomponents the offset is the sum of
the sub-hour result and the hour amount, in that order, before negation. -/
def Calculate (choice : Choice) (p : Pieces) (n : Int) : Prop :=
  ∃ hours, Component choice p.hour hours ∧
    match p.tail with
    | .hours =>
      let offset := hours * millisecondsPerHour * nanosecondsPerMillisecond
      n = if p.sign = 45 then -offset else offset
    | tail => ∃ sub, SubSteps choice tail sub ∧
      let offset := sub + hours * millisecondsPerHour * nanosecondsPerMillisecond
      n = if p.sign = 45 then -offset else offset

/-- The syntax-directed operation on a UTCOffset node, using the source
text matched by its children. -/
def Steps (choice : Choice) (rootNode : Node) (n : Int) : Prop :=
  ∃ p, extract rootNode = some p ∧ Calculate choice p n

theorem sub_iff (choice : Choice) {t : Tail} (v : t.valid) (more : t ≠ .hours) (x : Int) :
    SubSteps choice t x ↔ x = ((DecimalMV.value t.mins * 60 + DecimalMV.value t.secs : Int) *
      1000000000 + DecimalMV.value (nsDigits t.fraction)) := by
  have minute : secondsPerMinute = 60 := rfl
  have second : nanosecondsPerSecond = 1000000000 := by decide
  have empty : DecimalMV.value [] = 0 := rfl
  cases t with
  | hours => exact absurd rfl more
  | minutes e m =>
    simp only [SubSteps,component choice v,exists_eq_left,Tail.mins,Tail.secs,Tail.fraction,
      nsDigits,empty,minute,second]
    omega
  | seconds e m sec f =>
    obtain ⟨hm,hsec,hf⟩ := v
    simp only [SubSteps,Tail.mins,Tail.secs,Tail.fraction,minute,second]
    constructor
    · rintro ⟨a,b,ca,cb,rest⟩
      rw [component choice hm] at ca
      rw [component choice hsec] at cb
      subst ca cb
      rcases hf with rfl|frac
      · rw [ite_eq_left rfl] at rest
        rw [rest,nsDigits,empty]
        omega
      · have ne : f ≠ [] := by obtain ⟨_,_,rfl,_⟩ := frac; simp
        rw [ite_eq_right ne] at rest
        obtain ⟨c,cc,rfl⟩ := rest
        rw [nano_component choice frac] at cc
        rw [cc]
    · intro eq
      refine ⟨_,_,(component choice hm _).mpr rfl,(component choice hsec _).mpr rfl,?_⟩
      rcases hf with rfl|frac
      · rw [ite_eq_left rfl,eq,nsDigits,empty]
        omega
      · have ne : f ≠ [] := by obtain ⟨_,_,rfl,_⟩ := frac; simp
        rw [ite_eq_right ne]
        exact ⟨_,(nano_component choice frac _).mpr rfl,eq⟩

theorem calculate_iff (choice : Choice) {p : Pieces} (ok : p.valid) (n : Int) :
    Calculate choice p n ↔ n = p.amount := by
  obtain ⟨sign,hour,tail⟩ := p
  obtain ⟨hs,hh,ht⟩ := ok
  have hourMs : millisecondsPerHour = 3600000 := by decide
  have milli : nanosecondsPerMillisecond = 1000000 := by decide
  have empty : DecimalMV.value [] = 0 := rfl
  unfold Calculate
  rw [Pieces.amount]
  simp only [component choice hh,exists_eq_left,hourMs,milli,Number.signed,beq_iff_eq,
    Int.natCast_add,Int.natCast_mul]
  cases tail with
  | hours =>
    simp only [Tail.mins,Tail.secs,Tail.fraction,nsDigits,empty]
    split <;> omega
  | minutes e m =>
    simp only [sub_iff choice ht (by simp),exists_eq_left]
    split <;> omega
  | seconds e m sec f =>
    simp only [sub_iff choice ht (by simp),exists_eq_left]
    split <;> omega

/-- Acceptance is equivalent to a complete parse, including on strings
containing unpaired surrogates or supplementary code points. -/
theorem parsesAsUTCOffset_iff (s : JSString) :
    parsesAsUTCOffset s ↔ Nonempty (RuntimeParse .UTCOffset s) := by
  constructor
  · intro yes
    obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨p,h,tx⟩ := recognized ok
    exact accepts h tx
  rintro ⟨d⟩
  obtain ⟨_,_,h,tx⟩ := parsed d
  exact (offset_exists s).mpr ⟨_,scanned h tx⟩

/-- Every individual derivation has exactly the scanner's integer result,
regardless of the decimal rounding policy. -/
theorem agrees (choice : Choice) (d : RuntimeParse .UTCOffset s) (n : Int) :
    Steps choice (root d) n ↔ parseTimeZoneOffsetString s = some n := by
  obtain ⟨p,h,ok,tx⟩ := parsed d
  simp only [Steps,h,Option.some.injEq,exists_eq_left',calculate_iff choice ok,scanned ok tx]
  exact eq_comm

theorem parseTimeZoneOffsetString_iff (choice : Choice) (s : JSString) (n : Int) :
    parseTimeZoneOffsetString s = some n ↔
      ∃ d : RuntimeParse .UTCOffset s, Steps choice (root d) n := by
  constructor
  · intro yes
    obtain ⟨d⟩ := (parsesAsUTCOffset_iff s).mp ((offset_exists s).mpr ⟨n,yes⟩)
    exact ⟨d,(agrees choice d n).mpr yes⟩
  rintro ⟨d,ok⟩
  exact (agrees choice d n).mp ok

theorem no_result_iff (s : JSString) :
    parseTimeZoneOffsetString s = none ↔ ¬ Nonempty (RuntimeParse .UTCOffset s) := by
  rw [← parsesAsUTCOffset_iff,offset_exists]
  cases parseTimeZoneOffsetString s <;> simp

end Ecma262.ValueDomain.DateAudit.Offset
