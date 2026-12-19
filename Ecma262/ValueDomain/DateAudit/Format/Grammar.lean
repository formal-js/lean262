module

public import Ecma262.Runtime.DateParse
public import Ecma262.Grammar.StringNumeric.SignedInteger

@[expose] public section

/-!
The date interchange syntax is presented as a table and lists of
alternatives (draft lines 34519–34645). Shape and ranges are separate:
a field with the right width but the wrong value must not be passed to
an implementation-specific date parser.
-/

namespace Ecma262.ValueDomain.DateAudit.Format
open Grammar Grammar.StringNumeric Ecma262.Runtime.DateParse
abbrev DateFields := Ecma262.Runtime.DateParse.Fields


structure Digits (k : Nat) (xs : Input) (n : Nat) : Prop where
  width : xs.length = k
  digit : DecimalMV.Valid xs
  value : DecimalMV.value xs = n

inductive Year : Input → DateFields → Prop
  | normal (y : Digits 4 xs n) : Year xs {year := n}
  | expanded (sign : c = 43 ∨ c = 45) (y : Digits 6 xs n) :
      Year (c::xs) {year := Number.signed (c == 45) n,validYear := c != 45 || n != 0}

inductive Calendar : Input → DateFields → Prop
  | year (y : Year ys f) : Calendar ys f
  | month (y : Year ys f) (m : Digits 2 ms n) :
      Calendar (ys ++ 45 :: ms) {f with month := n}
  | full (y : Year ys f) (m : Digits 2 ms n) (d : Digits 2 ds k) :
      Calendar (ys ++ 45 :: (ms ++ 45 :: ds)) {f with month := n,day := k}

inductive Clock (date : DateFields) : Input → DateFields → Prop
  | minutes (hour : Digits 2 hs h) (minute : Digits 2 ms m) :
      Clock date (hs ++ 58 :: ms) {date with hour := h,minute := m,offset := none}
  | seconds (hour : Digits 2 hs h) (minute : Digits 2 ms m) (second : Digits 2 ss s) :
      Clock date (hs ++ 58 :: (ms ++ 58 :: ss))
        {date with hour := h,minute := m,second := s,offset := none}
  | millis (hour : Digits 2 hs h) (minute : Digits 2 ms m) (second : Digits 2 ss s)
      (fraction : Digits 3 fs k) :
      Clock date (hs ++ 58 :: (ms ++ 58 :: (ss ++ 46 :: fs)))
        {date with hour := h,minute := m,second := s,ms := k,offset := none}

inductive Zone (date : DateFields) : Input → DateFields → Prop
  | localTime : Zone date [] date
  | zulu : Zone date [90] {date with offset := some 0}
  | offset (sign : c = 43 ∨ c = 45) (hour : Digits 2 [a,b] h) (minute : Digits 2 [x,y] m) :
      Zone date [c,a,b,58,x,y] {date with
        offset := some (Number.signed (c == 45) ((h*60 + m)*60000)),validOffset := h < 24 && m < 60}

inductive Shape : Input → DateFields → Prop
  | date (calendar : Calendar ds f) : Shape ds f
  | dateTime (calendar : Calendar ds d) (clock : Clock d ts c) (zone : Zone c zs f) :
      Shape (ds ++ 84 :: (ts ++ zs)) f

def InBounds (f : DateFields) : Prop :=
  f.validYear ∧ f.validOffset ∧ 1 ≤ f.month ∧ f.month ≤ 12 ∧ 1 ≤ f.day ∧ f.day ≤ 31 ∧
  f.minute ≤ 59 ∧ f.second ≤ 59 ∧ f.ms ≤ 999 ∧
  (f.hour ≤ 23 ∨ f.hour = 24 ∧ f.minute = 0 ∧ f.second = 0 ∧ f.ms = 0)

def Valid (xs : Input) (f : DateFields) := Shape xs f ∧ InBounds f

theorem Digits.read (h : Digits k xs n) (positive : 0 < k) :
    NumericText.readDigits decimal xs = some n := by
  rw [← h.value]
  apply read_decimal _ h.digit
  rintro rfl
  have := h.width
  simp at this
  omega

theorem Digits.prefix (h : Digits k xs n) (positive : 0 < k) (tail : Input) :
    Runtime.DateParse.digits k (xs ++ tail) = some (n,tail) := by
  simp only [Runtime.DateParse.digits,List.take_left' h.width,List.drop_left' h.width,
    guard,h.width,ite_true,h.read positive]
  rfl

theorem read_digits (len : xs.length = k)
    (ok : NumericText.readDigits decimal xs = some n) : Digits k xs n := by
  obtain ⟨ne,valid⟩ := (read_iff ..).mp ⟨_,ok⟩
  have digit : DecimalMV.Valid xs := fun c m => (decimal_test c).mp (valid c m)
  rw [read_decimal xs digit ne] at ok
  exact ⟨len,digit,Option.some.inj ok⟩

theorem scanned_digits (ok : Runtime.DateParse.digits k xs = some (n,tail)) :
    ∃ ds, Digits k ds n ∧ xs = ds ++ tail := by
  simp only [Runtime.DateParse.digits,guard,Option.bind_eq_bind] at ok
  split at ok
  next len =>
    cases value : NumericText.readDigits decimal (xs.take k) with
    | none => rw [value] at ok;contradiction
    | some m =>
      rw [value] at ok
      cases ok
      exact ⟨_,read_digits len value,(List.take_append_drop _ _).symm⟩
  contradiction

theorem Digits.ascii (h : Digits k xs n) : Allowed xs := by
  intro c hc
  have := h.digit c hc
  omega

theorem Digits.max (h : Digits k xs n) : n < 10^k := by
  rw [← h.value,← h.width]
  exact DecimalMV.value_lt xs h.digit

end Ecma262.ValueDomain.DateAudit.Format
