module

public import Ecma262.ValueDomain.DateAudit.Format.Clock

@[expose] public section

namespace Ecma262.ValueDomain.DateAudit.Format
open Grammar Grammar.StringNumeric Ecma262.Runtime Ecma262.Runtime.DateParse

theorem Shape.read (h : Shape xs f) : readISO xs = some f := by
  cases h with
  | date cal =>
    have base := cal.prefix [] (by decide)
    rw [List.append_nil] at base
    rw [readISO,base]
    rfl
  | dateTime cal clock zone =>
    rw [readISO,cal.prefix _ (by simp)]
    simp only [Option.bind_eq_bind,Option.bind_some,List.isEmpty_cons,Bool.false_eq_true,
      ite_false,clock.prefix zone]
    exact zone.read

theorem read_iff (xs : Input) (f : DateFields) : readISO xs = some f ↔ Shape xs f := by
  refine ⟨?_,Shape.read⟩
  intro ok
  simp only [readISO,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at ok
  obtain ⟨⟨date,tail⟩,h,ok⟩ := ok
  obtain ⟨ds,cal,rfl⟩ := calendar_scanned h
  cases tail with
  | nil =>
    cases ok
    rw [List.append_nil]
    exact .date cal
  | cons c cs =>
    simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false] at ok
    split at ok
    next same =>
      rw [Option.bind_eq_some_iff] at ok
      obtain ⟨⟨time,rest⟩,e,ok⟩ := ok
      obtain ⟨ts,clock,eq⟩ := clock_scanned e
      cases same
      subst_vars
      exact .dateTime cal clock (zone_scanned ok)
    contradiction

theorem Shape.unique (a : Shape xs f) (b : Shape xs g) : f = g :=
  Option.some.inj (a.read.symm.trans b.read)

def ASCII (xs : Input) := ∀ c ∈ xs, c ≤ 90

theorem ASCII.append (a : ASCII xs) (b : ASCII ys) : ASCII (xs ++ ys) :=
  fun c hc => (List.mem_append.mp hc).elim (a c) (b c)

theorem ASCII.prepend (a : ASCII xs) (h : c ≤ 90) : ASCII (c::xs) := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl|m
  · exact h
  exact a k m

theorem Digits.chars (h : Digits k xs n) : ASCII xs :=
  fun c hc => Nat.le_trans (h.digit c hc).2 (by decide)

theorem Year.chars (h : Year xs f) : ASCII xs := by
  cases h with
  | normal y => exact y.chars
  | expanded sign y => exact y.chars.prepend (by omega)

theorem Calendar.chars (h : Calendar xs f) : ASCII xs := by
  cases h with
  | year y => exact y.chars
  | month y m => exact y.chars.append (m.chars.prepend (by decide))
  | full y m d =>
    exact y.chars.append ((m.chars.append (d.chars.prepend (by decide))).prepend (by decide))

theorem Clock.chars (h : Clock date xs f) : ASCII xs := by
  cases h with
  | minutes hh m => exact hh.chars.append (m.chars.prepend (by decide))
  | seconds hh m s =>
    exact hh.chars.append ((m.chars.append (s.chars.prepend (by decide))).prepend (by decide))
  | millis hh m s ms =>
    have last := s.chars.append (ms.chars.prepend (by decide : 46 ≤ 90))
    exact hh.chars.append ((m.chars.append (last.prepend (by decide))).prepend (by decide))

theorem Zone.chars (h : Zone date xs f) : ASCII xs := by
  cases h with
  | localTime | zulu => simp [ASCII]
  | offset sign hh m =>
    exact (hh.chars.append (m.chars.prepend (by decide : 58 ≤ 90))).prepend (by omega)

theorem Shape.chars (h : Shape xs f) : ASCII xs := by
  cases h with
  | date cal => exact cal.chars
  | dateTime cal clock zone =>
    exact cal.chars.append ((clock.chars.append zone.chars).prepend (by decide))

theorem Shape.allowed (h : Shape xs f) : Allowed xs :=
  fun c hc => .inl (Nat.lt_of_le_of_lt (h.chars c hc) (by decide))

theorem points_iff (s : JSString) (f : DateFields) :
    Shape ((UTF16.stringToCodePoints s).map Fin.val) f ↔ Shape (s.val.map Fin.val) f := by
  constructor
  · intro h
    rw [code_units s h.allowed]
    exact h
  · intro h
    have raw := input_units s h.allowed
    have map := congrArg spelling raw
    rw [tokens,spell_input,spell_input,List.map_map] at map
    have codes := List.map_congr_left (l := s.val.map Fin.val)
      (f := Fin.val ∘ point) (g := id)
      (fun c hc => Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (h.chars c hc) (by decide : 90 < 1114112)))
    rwa [map,codes,List.map_id]

end Ecma262.ValueDomain.DateAudit.Format
