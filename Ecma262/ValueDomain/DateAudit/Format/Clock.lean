module

public import Ecma262.ValueDomain.DateAudit.Format.Calendar

@[expose] public section

namespace Ecma262.ValueDomain.DateAudit.Format
open Ecma262.Runtime Ecma262.Runtime.DateParse

theorem Zone.ends (z : Zone f xs g) :
    xs.head? ≠ some 58 ∧ xs.head? ≠ some 46 := by
  cases z with
  | localTime | zulu => decide
  | offset sign _ _ => simp;omega

theorem Zone.read (z : Zone f xs g) : DateParse.zone f xs = some g := by
  cases z with
  | localTime | zulu => rfl
  | offset sign h m =>
    simp only [DateParse.zone,guard,sign,ite_true,h.read (by decide),m.read (by decide)]
    rfl

theorem zone_scanned (ok : DateParse.zone f xs = some g) : Zone f xs g := by
  unfold DateParse.zone at ok
  split at ok
  · cases ok;exact .localTime
  · cases ok;exact .zulu
  next c a b x y =>
    simp only [guard,Option.bind_eq_bind,Option.pure_def] at ok
    split at ok
    next sign =>
      simp only [Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at ok
      obtain ⟨h,hh,m,mm,rfl⟩ := ok
      exact .offset sign (read_digits rfl hh) (read_digits rfl mm)
    · contradiction
  · contradiction

theorem Clock.prefix (h : Clock f xs g) (z : Zone g tail result) :
    DateParse.clock f (xs ++ tail) = some (g,tail) := by
  have endText := z.ends
  cases h with
  | minutes hh mm =>
    simp only [DateParse.clock,List.append_assoc,List.cons_append,Option.bind_eq_bind,
      Option.bind_some,hh.prefix (by decide),mm.prefix (by decide)]
    cases tail with
    | nil => rfl
    | cons c cs =>
      have ne : c ≠ 58 := by simpa using endText.1
      simp [ne]
  | seconds hh mm ss =>
    simp only [DateParse.clock,List.append_assoc,List.cons_append,Option.bind_eq_bind,
      Option.bind_some,hh.prefix (by decide),mm.prefix (by decide),ss.prefix (by decide)]
    cases tail with
    | nil => rfl
    | cons c cs =>
      have ne : c ≠ 46 := by simpa using endText.2
      simp [ne]
  | millis hh mm ss fs =>
    simp only [DateParse.clock,List.append_assoc,List.cons_append,Option.bind_eq_bind,
      Option.bind_some,hh.prefix (by decide),mm.prefix (by decide),ss.prefix (by decide),
      fs.prefix (by decide)]
    rfl

theorem clock_scanned (ok : DateParse.clock f xs = some (g,rest)) :
    ∃ ts, Clock f ts g ∧ xs = ts ++ rest := by
  simp only [DateParse.clock,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at ok
  obtain ⟨⟨hour,more⟩,eh,ok⟩ := ok
  obtain ⟨hs,h,rfl⟩ := scanned_digits eh
  split at ok
  next tail =>
    cases tail
    rw [Option.bind_eq_some_iff] at ok
    obtain ⟨⟨minute,u⟩,em,ok⟩ := ok
    obtain ⟨ms,m,rfl⟩ := scanned_digits em
    simp only at ok
    split at ok
    next tail =>
      rw [Option.bind_eq_some_iff] at ok
      obtain ⟨⟨second,v⟩,es,ok⟩ := ok
      obtain ⟨ss,s,rfl⟩ := scanned_digits es
      simp only at ok
      split at ok
      next tail =>
        rw [Option.bind_eq_some_iff] at ok
        obtain ⟨⟨nano,w⟩,ef,ok⟩ := ok
        obtain ⟨frac,d,rfl⟩ := scanned_digits ef
        cases ok
        exact ⟨_,.millis h m s d,by simp⟩
      next => cases ok;exact ⟨_,.seconds h m s,by simp⟩
    next => cases ok;exact ⟨_,.minutes h m,by simp⟩
  contradiction

end Ecma262.ValueDomain.DateAudit.Format
