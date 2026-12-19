module

public import Ecma262.Runtime.ParseGlobalsAudit.Radix
public import Ecma262.ValueDomain.Real

@[expose] public section

namespace Ecma262.Runtime.ParseGlobalsAudit
open ParseGlobals NumericText ValueDomain

/-- The substring begins after the optional sign and radix prefix.
The suffix is empty or starts with the first non-digit. -/
def NumberString (xs : List Nat) (r : Int) (neg : Bool) (base : Radix)
    (digits : List Nat) : Prop :=
  ∃ body rest suffix, Sign xs neg body ∧ Selection r body base rest ∧
    Initial (IsDigit base) rest digits suffix

theorem scan_rule {digits : List Nat} (policy : ParseIntPolicy) (ok : NumberString xs r neg base digits) :
    parseInteger policy xs r =
      if digits = [] then none else some (neg,mathInt policy base digits) := by
  obtain ⟨body,rest,suffix,sg,select,initial⟩ := ok
  have a := (sign_iff ..).mp sg
  have b := (select_iff ..).mp select
  have c := ((initial_iff (isDigit_iff base) rest digits suffix).mp initial).1
  unfold parseInteger
  simp only [a,b]
  subst digits
  simp

theorem number_string_exists (valid : Acceptable r) (xs : List Nat) :
    ∃ neg base digits, NumberString xs r neg base digits := by
  obtain ⟨⟨neg,body⟩,eq⟩ := Exists.intro (sign xs) (rfl : sign xs = _)
  cases h : selectRadix r body with
  | none => exact False.elim ((select_none ..).mp h valid)
  | some pair =>
    obtain ⟨base,rest⟩ := pair
    exact ⟨neg,base,_,body,rest,_,(sign_iff ..).mpr eq,(select_iff ..).mpr h,
      (initial_iff (isDigit_iff base) rest _ _).mpr ⟨rfl,rfl⟩⟩

theorem invalid_radix (p : ParseIntPolicy) (xs : List Nat) (bad : ¬ Acceptable r) :
    parseInteger p xs r = none := by
  unfold parseInteger
  generalize sign xs = pair
  obtain ⟨neg,body⟩ := pair
  simp only [(select_none r body).mpr bad]
  rfl

inductive ReadInteger (p : ParseIntPolicy) (xs : List Nat) (r : Int) :
    Option (Bool × Int) → Prop where
  | invalid (bad : ¬ Acceptable r) : ReadInteger p xs r none
  | empty (noInput : xs = []) : ReadInteger p xs r none
  | noDigits (scan : NumberString xs r neg base []) : ReadInteger p xs r none
  | integer (scan : NumberString xs r neg base ds) (nonempty : ds ≠ [])
      (ok : MathInteger p base ds n) : ReadInteger p xs r (some (neg,n))

theorem read_integer_iff (p : ParseIntPolicy) (xs : List Nat) (r : Int)
    (out : Option (Bool × Int)) :
    ReadInteger p xs r out ↔ parseInteger p xs r = out := by
  constructor
  · intro read
    cases read with
    | invalid bad => exact invalid_radix _ _ bad
    | empty e =>
      subst xs
      unfold parseInteger
      change (do
        let (b,rest) ← selectRadix r []
        let ds := rest.takeWhile (fun c => digitValue c < b.val)
        if ds.isEmpty then return ← none
        return (false,mathInt p b ds)) = _
      cases h : selectRadix r [] with
      | none => rfl
      | some v =>
        obtain ⟨b,rest⟩ := v
        have eq : rest = [] := by
          rcases ((select_iff ..).mpr h).2 with ⟨_,_,e⟩|⟨_,_,e⟩ <;> exact e
        subst rest
        rfl
    | noDigits scan => simp [scan_rule p scan]
    | integer scan ne ok =>
      rw [scan_rule p scan,ite_eq_right ne,((math_integer_iff ..).mp ok).2]
  rintro rfl
  by_cases valid : Acceptable r
  · obtain ⟨neg,b,ds,scan⟩ := number_string_exists valid xs
    rw [scan_rule p scan]
    split
    next empty => subst ds; exact .noDigits scan
    next ne =>
      refine .integer scan ne ((math_integer_iff ..).mpr ⟨?_,rfl⟩)
      obtain ⟨_,_,_,_,_,ini⟩ := scan
      exact ini.2.1
  rw [invalid_radix p xs valid]
  exact .invalid valid

/-- Step 16 uses 𝔽 of the signed mathematical integer. The preceding
special case is required because a mathematical integer carries no sign
on zero, while a Number does. -/
def output : Option (Bool × Int) → Number
  | none => .nan
  | some (neg,n) =>
    if neg ∧ n = 0 then .negZero else (Real.ofInt ((if neg then -1 else 1) * n)).toNumber

def IntResult (p : ParseIntPolicy) (s : JSString) (r : Int) (result : Number) : Prop :=
  ∃ us read, Trimmed s us ∧ ReadInteger p (us.map Fin.val) r read ∧ result = output read

theorem parse_int_iff (p : ParseIntPolicy) (s : JSString) (r : Int) (n : Number) :
    IntResult p s r n ↔ parseIntString p s r = n := by
  simp only [IntResult,trimmed_iff,read_integer_iff,exists_and_left,exists_eq_left,exists_eq_left']
  unfold parseIntString
  generalize parseInteger p ((trimStart s).map Fin.val) r = read
  cases read with
  | none => simp [output,eq_comm]
  | some pair =>
    obtain ⟨neg,i⟩ := pair
    cases neg <;> simp [output,Real.toNumber_ofInt,eq_comm]

end Ecma262.Runtime.ParseGlobalsAudit
