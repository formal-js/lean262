module

public import Ecma262.ValueDomain.DateAudit.Format.Shape
public import Ecma262.TimeValues

@[expose] public section

namespace Ecma262.ValueDomain.DateAudit.Format
open Ecma262.Runtime Ecma262.Runtime.DateParse

/-- Missing fields have already been replaced by their default values
by the corresponding Shape alternative. The civil-day calculation works
at the lower endpoint even though April 1 of that year lies out of range. -/
def wall (f : DateFields) (ok : InBounds f) : Int :=
  let m : Fin 12 := ⟨f.month-1,by unfold InBounds at ok;omega⟩
  Date.civilDay f.year m f.day * 86400000 + f.hour * 3600000 + f.minute * 60000 +
    f.second * 1000 + f.ms

theorem wall_valid {f : DateFields} (ok : InBounds f) :
    f.wall = some (wall f ok) := by
  unfold InBounds at ok
  have core : 1 ≤ f.day ∧ f.day ≤ 31 ∧ f.minute < 60 ∧ f.second < 60 ∧ f.ms < 1000 := by omega
  have clock : f.hour < 24 ∨ f.hour = 24 ∧ f.minute + f.second + f.ms = 0 := by omega
  have month : 1 ≤ f.month ∧ f.month ≤ 12 := by omega
  simp only [Fields.wall,guard,ok.1,ok.2.1,Bool.and_self,ite_true,core,clock,and_self,
    dite_eq_left month,Option.bind_eq_bind,Option.pure_def,Option.bind_some]
  rfl

theorem bounds_of_wall {f : DateFields} (eq : f.wall = some z) : InBounds f := by
  simp only [Fields.wall,guard,Option.bind_eq_bind,Option.pure_def] at eq
  split at eq
  next good =>
    have both := Bool.and_eq_true_iff.mp good
    rw [Option.bind_some] at eq
    split at eq
    next core =>
      rw [Option.bind_some] at eq
      split at eq
      next clock =>
        rw [Option.bind_some] at eq
        split at eq
        · exact ⟨both.1,both.2,by omega⟩
        · contradiction
      · contradiction
    · contradiction
  contradiction

theorem wall_iff (f : DateFields) (z : Int) :
    f.wall = some z ↔ ∃ ok : InBounds f, wall f ok = z := by
  constructor
  · intro h
    have ok := bounds_of_wall h
    exact ⟨ok,Option.some.inj ((wall_valid ok).symm.trans h)⟩
  rintro ⟨ok,rfl⟩
  exact wall_valid ok

theorem invalid {f : DateFields} (bad : ¬ InBounds f) : f.wall = none := by
  cases e : f.wall with
  | some n => exact False.elim (bad (bounds_of_wall e))
  | none => rfl

theorem Calendar.default (h : Calendar xs f) :
    f.hour = 0 ∧ f.minute = 0 ∧ f.second = 0 ∧ f.ms = 0 ∧
      f.offset = some 0 ∧ f.validOffset := by
  cases h with
  | year y | month y _ | full y _ _ => cases y <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Clock.default (h : Clock base xs f) : f.offset = none := by cases h <;> rfl

theorem Zone.default (h : Zone base xs f) (localClock : base.offset = none) :
    f.offset = none ↔ xs = [] := by
  cases h <;> simp [localClock]

theorem Calendar.year_bound (h : Calendar xs f) : f.year.natAbs ≤ 999999 := by
  have small {ys g} (ok : Year ys g) : g.year.natAbs ≤ 999999 := by
    cases ok with
    | normal y => have := y.max;simp;omega
    | expanded _ y =>
      have := y.max
      simp only [Number.signed]
      split <;> omega
  cases h with
  | year y | month y _ | full y _ _ => have bound := small y;exact bound

theorem Shape.year_bound (h : Shape xs f) : f.year.natAbs ≤ 999999 := by
  cases h with
  | date cal => exact cal.year_bound
  | dateTime cal clock zone =>
    cases zone <;> cases clock <;> exact cal.year_bound

theorem Shape.offset_bound (h : Shape xs f) (ok : InBounds f) (value : f.offset = some d) :
    d % 60000 = 0 ∧ d.natAbs < 86400000 := by
  cases h with
  | date cal =>
    rw [cal.default.2.2.2.2.1] at value
    cases value;decide
  | dateTime cal clock zone =>
    cases zone with
    | localTime => rw [clock.default] at value;contradiction
    | zulu => cases value;decide
    | offset _ _ _ =>
      have valid := ok.2.1
      simp only [Bool.and_eq_true,decide_eq_true_eq] at valid
      cases value
      unfold Number.signed
      split <;> omega

end Ecma262.ValueDomain.DateAudit.Format
