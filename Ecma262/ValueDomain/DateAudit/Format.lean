module

public import Ecma262.ValueDomain.DateAudit.Format.Values

@[expose] public section

/-!
Date Time String Format (34516–34642) and Date.parse (34868–34883).
The ISO branch is characterized on arbitrary Strings. The optional
implementation-specific parser is kept separate from recognized shapes,
even when a shape has out-of-range fields or an out-of-range instant.
-/

namespace Ecma262.ValueDomain.DateAudit.Format
open Ecma262.Runtime Ecma262.Runtime.DateParse

def points (s : JSString) := (UTF16.stringToCodePoints s).map Fin.val

theorem recognized (s : JSString) (f : DateFields) :
    readISO (s.val.map Fin.val) = some f ↔ Shape (points s) f := by
  rw [read_iff,points,points_iff]

theorem fallback_iff (s : JSString) :
    readISO (s.val.map Fin.val) = none ↔ ∀ f, ¬ Shape (points s) f := by
  simp only [← recognized]
  cases readISO (s.val.map Fin.val) <;> simp

theorem valid_iff (s : JSString) (f : DateFields) :
    Valid (points s) f ↔
      readISO (s.val.map Fin.val) = some f ∧ f.wall.isSome := by
  rw [Valid,recognized,Option.isSome_iff_exists]
  exact and_congr_right (fun _ => ⟨fun ok => ⟨_,wall_valid ok⟩,fun ⟨_,h⟩ => bounds_of_wall h⟩)

/-- Date-only and Z forms have zero offset. The offset-free date-time
case alone uses the system time zone. -/
inductive Resolution (sys : TimeZone.System) (f : DateFields) : Number → Prop
  | invalid (bad : ¬ InBounds f) : Resolution sys f .nan
  | explicit (ok : InBounds f) (zone : f.offset = some d)
      (range : (wall f ok - d).natAbs ≤ 8640000000000000) :
      Resolution sys f (.ofInt (wall f ok - d))
  | outside (ok : InBounds f) (zone : f.offset = some d)
      (large : 8640000000000000 < (wall f ok - d).natAbs) : Resolution sys f .nan
  | localTime (ok : InBounds f) (zone : f.offset = none)
      (utc : TimeZone.utc? sys (.ofInt (wall f ok)) = some n) :
      Resolution sys f (Date.timeClip n)
  | unrecognizable (ok : InBounds f) (zone : f.offset = none)
      (absent : TimeZone.utc? sys (.ofInt (wall f ok)) = none) : Resolution sys f .nan

def localResult : Option Number → Number
  | none => .nan
  | some n => Date.timeClip n

/-- Factor out the local-zone lookup from Fields.resolve. Reuse the
compiler's own match eliminators so that conversion does not first
unfold a symbolic time-zone database or arbitrary-precision rounding. -/
def finish (utc : Number → Option Number) (zone reading : Option Int) : Number :=
  Id.run (DateParse.Fields.resolve.match_1 (fun _ => Id Number) reading
    (fun ms => DateParse.Fields.resolve.match_1 (fun _ => Id Number) zone
      (fun d => pure (clipped (ms-d)))
      (fun _ => DateParse.Fields.resolve.match_2 (fun _ => Id Number) (utc (.ofInt ms))
        (fun n => pure (Date.timeClip n)) (fun _ => pure .nan)))
    (fun _ => pure .nan))

theorem finish_none (utc : Number → Option Number) (zone : Option Int) :
    finish utc zone none = .nan := rfl

theorem finish_known (utc : Number → Option Number) (d ms : Int) :
    finish utc (some d) (some ms) = clipped (ms-d) := rfl

theorem finish_local (utc : Number → Option Number) (ms : Int) :
    finish utc none (some ms) = localResult (utc (.ofInt ms)) := by
  unfold finish
  dsimp only [DateParse.Fields.resolve.match_1]
  generalize utc (.ofInt ms) = x
  cases x <;> rfl

theorem resolve_eq (sys : TimeZone.System) (f : DateFields) :
    f.resolve sys = finish (TimeZone.utc? sys) f.offset f.wall := rfl

theorem resolution (sys : TimeZone.System) (f : DateFields) :
    Resolution sys f (f.resolve sys) := by
  rw [resolve_eq]
  by_cases ok : InBounds f
  · rw [wall_valid ok]
    cases h : f.offset with
    | some d =>
      rw [finish_known]
      unfold clipped
      split
      next inside => exact .explicit ok h inside
      next outside => exact .outside ok h (by omega)
    | none =>
      rw [finish_local]
      cases e : TimeZone.utc? sys (.ofInt (wall f ok)) with
      | some n => exact .localTime ok h e
      | none => exact .unrecognizable ok h e
  · rw [invalid ok,finish_none]
    exact .invalid ok

theorem Resolution.unique {sys : TimeZone.System} {f : DateFields} {a b : Number}
    (h : Resolution sys f a) (k : Resolution sys f b) : a = b := by
  cases h <;> cases k <;> grind

theorem resolution_iff (sys : TimeZone.System) (f : DateFields) (n : Number) :
    Resolution sys f n ↔ f.resolve sys = n :=
  ⟨(resolution sys f).unique,fun e => by rw [← e];exact resolution sys f⟩

theorem parse_iff (r : Realm) (s : JSString) (n : Number) :
    DateParse.parse r s = n ↔
    (∃ f, Shape (points s) f ∧ Resolution r.timeZone f n) ∨
    (∀ f, ¬ Shape (points s) f) ∧
      (displayed r s = some n ∨ displayed r s = none ∧
        ((∃ t : Date.Time, r.dateFallback s = some t ∧ Number.ofInt t.val = n) ∨
          r.dateFallback s = none ∧ n = .nan)) := by
  simp only [← recognized,resolution_iff,DateParse.parse]
  cases readISO (s.val.map Fin.val) with
  | some f => simp
  | none =>
    cases displayed r s with
    | some v => simp
    | none => cases r.dateFallback s <;> simp [eq_comm]

theorem parse_shape (r : Realm) {s : JSString} {f : DateFields} (h : Shape (points s) f)
    (n : Number) : DateParse.parse r s = n ↔ Resolution r.timeZone f n := by
  rw [DateParse.parse,(recognized s f).mpr h,resolution_iff]

theorem reject_range (r : Realm) {s : JSString} {f : DateFields} (h : Shape (points s) f)
    (bad : ¬ InBounds f) : DateParse.parse r s = .nan :=
  (parse_shape r h _).mpr (.invalid bad)

/-- Expanded years outside the time-value range cannot reach a fallback.
The antecedent permits every syntactic form with an explicit UTC offset,
including the default zero offset for all three date-only forms. -/
theorem reject_instant (r : Realm) {s : JSString} {f : DateFields} (h : Valid (points s) f)
    (zone : f.offset = some d) (large : 8640000000000000 < (wall f h.2 - d).natAbs) :
    DateParse.parse r s = .nan :=
  (parse_shape r h.1 _).mpr (.outside h.2 zone large)

end Ecma262.ValueDomain.DateAudit.Format
