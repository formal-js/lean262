module

public import Ecma262.Grammar.StringNumeric.DecimalSound

@[expose] public section

namespace Ecma262.Grammar.StringNumeric
open NumericText

theorem number_body (choice : Choice) (s : JSString) (ok : Child .StrNumericLiteral node)
    (eq : Plain node.text → trim s = node.text) :
    strNumericValue choice node = some (stringToNumber choice s) ∧
      stringToNumber choice s ≠ .nan := by
  obtain ⟨r,m,_,ns,rfl,h⟩ := ok
  change _ ∈ rulesStrNumericLiteral at m
  simp only [rulesStrNumericLiteral,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl
  · obtain ⟨d,rfl,hd⟩ := h.only no_args
    simp only [tree_text,List.flatMap_cons,List.flatMap_nil,List.append_nil] at eq
    obtain ⟨plain,ne,noBase,n,mv,scan,numeric⟩ := decimal_sound choice hd
    specialize eq plain
    have value : stringToNumber choice s = n := by
      unfold stringToNumber
      rw [eq]
      generalize d.text = xs at *
      cases xs with
      | nil => contradiction
      | cons c cs => simp [noBase,scan]
    rw [value]
    obtain ⟨_,rfl⟩ := hd.form
    exact ⟨mv,numeric⟩
  · obtain ⟨d,rfl,hd⟩ := h.only no_sep
    simp only [tree_text,List.flatMap_cons,List.flatMap_nil,List.append_nil] at eq
    obtain ⟨plain,n,mv,scan⟩ := nondecimal_sound hd
    rw [← eq plain] at scan
    rw [(non_decimal choice s scan).1]
    obtain ⟨_,rfl⟩ := hd.form
    refine ⟨?_,rounded_not_nan _ _ _ _⟩
    change (nonDecimalMV _).bind (fun v => some (Number.ofInt (Int.ofNat v))) = _
    unfold treeOf at mv
    rw [mv]
    rfl

/-- Every successful derivation agrees with the executable scanner,
including negative zero, infinities, and either RoundMVResult choice. -/
theorem number_sound (choice : Choice) (p : RuntimeParse .StringNumericLiteral s) :
    stringNumericValue choice (root p) = some (stringToNumber choice s) ∧
      stringToNumber choice s ≠ .nan := by
  obtain ⟨ns,form,h⟩ := Kind.number.parsed s p
  change root p = treeOf .StringNumericLiteral ns at form
  rw [form]
  rcases h with ⟨empty,t⟩ | ⟨body,inner,good,eq⟩
  · rw [(empty_or_white choice s t).1]
    exact ⟨by simp [treeOf,stringNumericValue,empty],by simp [Number.zero]⟩
  · obtain ⟨mv,numeric⟩ := number_body choice s good eq
    exact ⟨by simp [treeOf,stringNumericValue,inner,mv],numeric⟩

/-- Conversely a non-NaN scanner result always admits a derivation of the
runtime goal on the decoded ECMAScript String. -/
theorem number_complete (choice : Choice) (s : JSString) (ok : stringToNumber choice s ≠ .nan) :
    Nonempty (RuntimeParse .StringNumericLiteral s) := by
  by_cases e : trim s = []
  · exact Kind.number.empty_parse s e
  cases non : nonDecimal (trim s) with
  | some m =>
    obtain ⟨plain,reads⟩ := nondecimal_scan non
    exact Kind.number.body_parse s plain
      (Reads.always (by change _ ∈ rulesStrNumericLiteral; exact .tail _ (.head _))
        (reads.asArg no_sep))
  | none =>
    cases scanned : decimalNumber choice (trim s) with
    | some n =>
      obtain ⟨plain,reads⟩ := decimal_reads scanned
      exact Kind.number.body_parse s plain
        (Reads.always (by change _ ∈ rulesStrNumericLiteral; exact .head _) (reads.asArg no_args))
    | none =>
      apply False.elim
      apply ok
      unfold stringToNumber
      generalize trim s = xs at *
      cases xs with
      | nil => contradiction
      | cons x xs => simp [non,scanned]

theorem number_failure_iff (choice : Choice) (s : JSString) :
    stringToNumber choice s = .nan ↔ ¬ Nonempty (RuntimeParse .StringNumericLiteral s) := by
  constructor
  · rintro failure ⟨p⟩
    exact (number_sound choice p).2 failure
  · intro bad
    by_cases failure : stringToNumber choice s = .nan
    · exact failure
    · exact False.elim (bad (number_complete choice s failure))

/-- Equality of the scanner's result and the syntax-directed operation on
arbitrary UTF-16 inputs. No assumptions about the implementation's choice
on long decimal coefficients or about input well-formedness are needed. -/
theorem number_iff (choice : Choice) (s : JSString) (result : Number) :
    StringToNumber choice s result ↔ stringToNumber choice s = result := by
  constructor
  · intro h
    cases h with
    | syntaxError bad => exact (number_failure_iff choice s).mpr bad
    | parsed p mv => exact Option.some.inj ((number_sound choice p).1.symm.trans mv)
  · rintro rfl
    by_cases failure : stringToNumber choice s = .nan
    · rw [failure]
      exact .syntaxError ((number_failure_iff choice s).mp failure)
    · obtain ⟨p⟩ := number_complete choice s failure
      exact .parsed p (number_sound choice p).1

end Ecma262.Grammar.StringNumeric
