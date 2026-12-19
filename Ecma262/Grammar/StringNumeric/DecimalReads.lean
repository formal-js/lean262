module

public import Ecma262.Grammar.StringNumeric.NonDecimal

@[expose] public section

namespace Ecma262.Grammar.StringNumeric
open NumericText

abbrev expAtom : Atom := .opt (.call .ExponentPart [.off .Sep])
abbrev decimalAtom : Atom := .call .DecimalDigits [.off .Sep]
abbrev infinityText : List Nat := [73,110,102,105,110,105,116,121]

theorem drop_shape {p : Nat → Bool} {xs ys : List Nat} (eq : xs.dropWhile p = c :: ys) :
    p c = false := by
  have h := List.head_dropWhile_not p (l:=xs) (by rw [eq]; simp)
  simpa [eq] using h

theorem exponent_reads {xs : List Nat} (ok : exponentValue (xs.dropWhile expDigit) = some e) :
    Plain (xs.dropWhile expDigit) ∧ Accepts [expAtom] (xs.dropWhile expDigit) := by
  cases h : xs.dropWhile expDigit with
  | nil => exact ⟨by simp [Plain],.skip .done⟩
  | cons c es =>
    have mark := drop_shape h
    simp [expDigit] at mark
    have alternatives : c = 69 ∨ c = 101 := by omega
    rw [h] at ok
    obtain ⟨plain,signed⟩ := signed_scan (xs:=es) ok
    have indicator : Reads .ExponentIndicator [c] := by
      refine Reads.always (rhs := [.chars [c]]) ?_
        (Accepts.chars [c] (by simp; omega) Accepts.done)
      change _ ∈ rulesExponentIndicator
      rcases alternatives with rfl | rfl <;> simp [rulesExponentIndicator]
    refine ⟨Plain.append (xs:=[c]) (by simp [Plain]; omega) plain, .take ?_⟩
    exact (Reads.always (nt:=.ExponentPart) (.head _)
      (indicator.cons no_args (signed.asArg pass_sep))).asArg no_sep

theorem point_shape (m : List Nat) :
    ∃ dot, m = mantissa (m.takeWhile (· != 46)) ((m.dropWhile (· != 46)).drop 1) dot ∧
      (dot = false → (m.dropWhile (· != 46)).drop 1 = []) := by
  have spell := List.takeWhile_append_dropWhile (p:=fun c => c != 46) (l:=m)
  cases h : m.dropWhile (· != 46) with
  | nil =>
    rw [h,List.append_nil] at spell
    exact ⟨false,spell.symm,fun _ => rfl⟩
  | cons c cs =>
    have stop := drop_shape h
    simp at stop
    subst c
    rw [h] at spell
    exact ⟨true,spell.symm,by simp⟩

theorem mantissa_reads (valid : ∀ d ∈ w ++ f, digitValue d < 10) (ne : w ++ f ≠ [])
    (nodot : dot = false → f = []) (exp : Accepts [expAtom] es) :
    Plain (mantissa w f dot) ∧ Reads .StrUnsignedDecimalLiteral (mantissa w f dot ++ es) := by
  have left : ∀ d ∈ w, digitValue d < Base.dec.radix.val := fun d h => valid d (by simp [h])
  have right : ∀ d ∈ f, digitValue d < Base.dec.radix.val := fun d h => valid d (by simp [h])
  have first (h : w ≠ []) := (digits_reads .dec h left)
  have second (h : f ≠ []) := (digits_reads .dec h right)
  cases dot with
  | false =>
    specialize nodot rfl
    subst f
    rw [List.append_nil] at ne
    exact ⟨Base.dec.plain left, Reads.always
      (by change _ ∈ rulesStrUnsignedDecimalLiteral; exact .tail _ (.tail _ (.tail _ (.head _))))
      ((first ne).cons no_sep exp)⟩
  | true =>
    have dotPlain : Plain [46] := by simp [Plain]
    refine ⟨(Base.dec.plain left).append (dotPlain.append (Base.dec.plain right)),?_⟩
    simp only [mantissa,ite_true,List.append_assoc,List.cons_append]
    by_cases empty : w = []
    · subst w
      simp only [List.nil_append] at ne ⊢
      exact Reads.always
        (by change _ ∈ rulesStrUnsignedDecimalLiteral; exact .tail _ (.tail _ (.head _)))
        (Accepts.chars [46] (by simp) ((second ne).cons no_sep exp))
    · refine Reads.always (rhs := [decimalAtom,.chars [46],.opt decimalAtom,expAtom])
        (by change _ ∈ rulesStrUnsignedDecimalLiteral; exact .tail _ (.head _))
        ((first empty).cons no_sep (Accepts.chars [46] (by simp) ?_))
      by_cases emptyF : f = []
      · subst f; exact .skip exp
      · exact .take ((second emptyF).cons no_sep exp)

def decimalOK (rest : List Nat) : Prop :=
  let m := rest.takeWhile expDigit
  let ds := m.takeWhile (· != 46) ++ (m.dropWhile (· != 46)).drop 1
  (∃ e, exponentValue (rest.dropWhile expDigit) = some e) ∧
    (ds ≠ [] ∧ ∀ c ∈ ds, digitValue c < 10)

theorem scanner_ok (ok : decimalNumber choice xs = some n) (spell : sign xs = (neg,rest))
    (finite : rest ≠ infinityText) : decimalOK rest := by
  let m := rest.takeWhile expDigit
  let ds := m.takeWhile (· != 46) ++ (m.dropWhile (· != 46)).drop 1
  let check := !ds.isEmpty && ds.all (fun c => decide (digitValue c < 10))
  have formula :
      (do
        let e ← exponentValue (rest.dropWhile expDigit)
        guard check
        let y := roundMVResult choice ds (e - ((m.dropWhile (· != 46)).drop 1).length)
        return if neg then y.unaryMinus else y) = some n := by
    unfold decimalNumber at ok
    rw [spell] at ok
    unfold infinityText at finite
    simp only [ite_eq_right finite] at ok
    unfold expDigit at *
    generalize rest.dropWhile (fun d => d != 69 && d != 101) = suffix at *
    cases suffix <;> exact ok
  cases exponent : exponentValue (rest.dropWhile expDigit) with
  | none => simp [exponent] at formula
  | some e =>
    refine ⟨⟨e,exponent⟩,?_⟩
    have passes : check = true := by
      cases h : check with
      | true => rfl
      | false => rw [exponent,h] at formula; contradiction
    change ds ≠ [] ∧ ∀ c ∈ ds, digitValue c < 10
    simpa [check,List.all_eq_true] using passes

theorem decimal_reads (ok : decimalNumber choice xs = some n) :
    Plain xs ∧ Reads .StrDecimalLiteral xs := by
  generalize spell : sign xs = pair
  obtain ⟨neg,rest⟩ := pair
  by_cases inf : rest = infinityText
  · subst rest
    have reads : Reads .StrUnsignedDecimalLiteral infinityText := by
      exact Reads.always (.head _) (Accepts.chars infinityText
        (by simp [infinityText]) Accepts.done)
    exact signed_reads spell reads (by simp [Plain,infinityText]) no_args rfl
  · obtain ⟨⟨e,exp⟩,ne,valid⟩ := scanner_ok ok spell inf
    obtain ⟨after,expOk⟩ := exponent_reads exp
    obtain ⟨dot,front,nodot⟩ := point_shape (rest.takeWhile expDigit)
    obtain ⟨before,reads⟩ := mantissa_reads valid ne nodot expOk
    rw [← front,List.takeWhile_append_dropWhile] at reads
    rw [← front] at before
    have plain := before.append after
    rw [List.takeWhile_append_dropWhile] at plain
    exact signed_reads spell reads plain no_args rfl

end Ecma262.Grammar.StringNumeric
