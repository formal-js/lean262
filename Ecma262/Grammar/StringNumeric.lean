module

public import Ecma262.Grammar.StringNumeric.Syntax

@[expose] public section

namespace Ecma262.Grammar
namespace StringNumeric
open NumericText

theorem white_iff (c : CodePoint) :
    white c.val = true ↔ [9,11,12,65279].contains c.val ∨
      Class.space.accepts c ∨ [10,13,8232,8233].contains c.val := by
  simp [white,Class.accepts]
  omega

theorem decimal_test (d : Nat) : digitValue d < 10 ↔ 48 ≤ d ∧ d ≤ 57 := by
  unfold digitValue
  repeat
    first | omega | split

theorem read_decimal (ds : List Nat) (valid : DecimalMV.Valid ds) (ne : ds ≠ []) :
    readDigits decimal ds = some (DecimalMV.value ds) := by
  let step : Nat → Nat → Option Nat := fun acc c => do
    guard (digitValue c < decimal.val)
    pure (acc * decimal.val + digitValue c : Nat)
  have aux (xs : List Nat) (ok : DecimalMV.Valid xs) (a : Nat) :
      xs.foldlM step a = some (xs.foldl (fun n c => 10*n + (c-48)) a) := by
    induction xs generalizing a with
    | nil => rfl
    | cons c xs ih =>
      have hc := ok c (by simp)
      have digit : digitValue c = c - 48 := by simp [digitValue,hc]
      have lt : digitValue c < decimal.val := (decimal_test c).mpr hc
      have first : step a c = some (10*a + (c-48)) := by
        simp only [step,guard,lt,ite_true]
        rw [digit, show decimal.val = 10 from rfl,Nat.mul_comm a]
        rfl
      rw [List.foldlM_cons,first]
      exact ih (fun x h => ok x (by simp [h])) _
  cases ds with
  | nil => contradiction
  | cons d ds => exact aux (d::ds) valid 0

def expDigit (c : Nat) := c != 69 && c != 101

def mantissa (w f : List Nat) (dot : Bool) : List Nat :=
  if dot then w ++ 46::f else w

inductive ExponentText : List Nat → Int → Prop where
  | absent : ExponentText [] 0
  | present (indicator : marker = 69 ∨ marker = 101) (computed : signedInteger xs = some e) :
      ExponentText (marker::xs) e

def exponentValue : List Nat → Option Int
  | [] => some 0
  | _ :: xs => signedInteger xs

theorem split_exponent {w f suffix : List Nat} {dot : Bool} {e : Int}
    (whole : DecimalMV.Valid w) (fraction : DecimalMV.Valid f) (exp : ExponentText suffix e) :
    let m := mantissa w f dot
    (m ++ suffix).takeWhile expDigit = m ∧
      exponentValue ((m ++ suffix).dropWhile expDigit) = some e := by
  intro m
  have good : ∀ c ∈ m, expDigit c = true := by
    intro c hc
    unfold m mantissa at hc
    split at hc
    · simp at hc
      rcases hc with left | rfl | right
      · have := whole c left; simp [expDigit]; omega
      · rfl
      · have := fraction c right; simp [expDigit]; omega
    · have := whole c hc; simp [expDigit]; omega
  rw [List.takeWhile_append_of_pos good,List.dropWhile_append_of_pos good]
  cases exp with
  | absent => simp [exponentValue]
  | present ind computed =>
    rcases ind with rfl | rfl <;> exact ⟨List.append_nil _,computed⟩

theorem split_point {w f : List Nat} {dot : Bool} (whole : DecimalMV.Valid w)
    (nodot : dot = false → f = []) :
    let m := mantissa w f dot
    m.takeWhile (· != 46) = w ∧ (m.dropWhile (· != 46)).drop 1 = f := by
  have good : ∀ c ∈ w, (c != 46) = true := by
    intro c hc
    have := whole c hc
    simp
    omega
  cases dot
  · have p := List.takeWhile_append_of_pos (l₂:=[]) good
    have q := List.dropWhile_append_of_pos (l₂:=[]) good
    simp only [List.append_nil] at p q
    simp [mantissa,p,q,nodot rfl]
  · simp [mantissa,List.takeWhile_append_of_pos good,List.dropWhile_append_of_pos good]

theorem decimal_scanner (choice : Choice) {xs w f suffix : List Nat} {dot negative : Bool} {e : Int}
    (whole : DecimalMV.Valid w) (fraction : DecimalMV.Valid f)
    (nodot : dot = false → f = []) (ne : w ++ f ≠ [])
    (exp : ExponentText suffix e) (spell : sign xs = (negative,mantissa w f dot ++ suffix)) :
    decimalNumber choice xs =
      some (let n := (decimalParts w f e).round choice; if negative then n.unaryMinus else n) := by
  obtain ⟨mant,exponent⟩ := split_exponent (dot := dot) whole fraction exp
  obtain ⟨front,back⟩ := split_point (f:=f) (dot:=dot) whole nodot
  let body := mantissa w f dot ++ suffix
  have finite : body ≠ [73,110,102,105,110,105,116,121] := by
    intro eq
    change body.takeWhile expDigit = _ at mant
    rw [eq] at mant
    have seen : 73 ∈ mantissa w f dot := by rw [← mant]; decide
    unfold mantissa at seen
    split at seen
    · simp at seen
      rcases seen with hw | hf
      · have := whole _ hw; omega
      · have := fraction _ hf; omega
    · have := whole _ seen; omega
  have ds : (w ++ f).all (fun c => decide (digitValue c < 10)) = true := by
    rw [List.all_eq_true]
    intro c hc
    rw [decide_eq_true_iff,decimal_test]
    exact (List.mem_append.mp hc).elim (whole c) (fraction c)
  change (mantissa w f dot ++ suffix) ≠ _ at finite
  unfold expDigit at mant exponent
  unfold decimalNumber
  rw [spell]
  have nonempty : (w ++ f).isEmpty = false := by simp [ne]
  simp only [ite_eq_right finite,mant,front,back,ds,nonempty]
  generalize (mantissa w f dot ++ suffix).dropWhile (fun d => d != 69 && d != 101) = es at *
  cases es with
  | nil =>
    simp [exponentValue] at exponent
    subst e
    rfl
  | cons head es =>
    change signedInteger es = some e at exponent
    simp only [exponent]
    rfl

theorem trim_body (s : JSString) (left body right : List Nat)
    (spell : s.val.map Fin.val = left ++ body ++ right)
    (before : ∀ c ∈ left, white c) (after : ∀ c ∈ right, white c)
    (inside : ∀ c ∈ body, white c = false) : trim s = body := by
  unfold trim
  rw [spell,List.append_assoc,List.dropWhile_append_of_pos before]
  have stop (a : List Nat) (xs : List Nat) (ok : ∀ c ∈ a, white c = false) :
      a ≠ [] → (a ++ xs).dropWhile white = a ++ xs := by
    cases a with
    | nil => simp
    | cons x xs =>
      intro _
      simp [ok x (by simp)]
  by_cases empty : body = []
  · subst body
    have h := List.dropWhile_append_of_pos (l₂:=[]) after
    simp at h
    simp [h]
  rw [stop body right inside empty,List.reverse_append]
  rw [List.dropWhile_append_of_pos (fun x h => after x (List.mem_reverse.mp h))]
  have rev := stop body.reverse [] (fun x h => inside x (List.mem_reverse.mp h)) (by simp [empty])
  simp only [List.append_nil] at rev
  rw [rev,List.reverse_reverse]

theorem non_decimal (up : Choice) (s : JSString) {n : Nat}
    (ok : nonDecimal (trim s) = some n) :
    stringToNumber up s = Number.ofInt n ∧ stringToBigInt s = some (Int.ofNat n) := by
  unfold stringToNumber stringToBigInt
  generalize trim s = xs at *
  cases xs with
  | nil => contradiction
  | cons x xs => simp [ok]

theorem empty_or_white (up : Choice) (s : JSString) (ok : trim s = []) :
    stringToNumber up s = .zero ∧ stringToBigInt s = some 0 := by
  simp [stringToNumber,stringToBigInt,ok]

theorem signed_integer (xs ds : List Nat) (neg : Bool)
    (spell : sign xs = (neg,ds)) (valid : DecimalMV.Valid ds) (ne : ds ≠ []) :
    signedInteger xs = some (Number.signed neg (DecimalMV.value ds)) := by
  simp [signedInteger,spell,read_decimal ds valid ne]

end StringNumeric
end Ecma262.Grammar
