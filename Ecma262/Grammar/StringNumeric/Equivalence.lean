module

public import Ecma262.Grammar.StringNumeric.NonDecimal

@[expose] public section

namespace Ecma262.Grammar.StringNumeric
open NumericText

theorem bigint_body (s : JSString) (ok : Child .StrIntegerLiteral node)
    (eq : Plain node.text → trim s = node.text) :
    ∃ n, strIntegerMV node = some n ∧ stringToBigInt s = some n := by
  obtain ⟨r,m,_,ns,rfl,h⟩ := ok
  change _ ∈ rulesStrIntegerLiteral at m
  simp only [rulesStrIntegerLiteral,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl
  · obtain ⟨d,rfl,hd⟩ := h.only no_sep
    simp only [tree_text,List.flatMap_cons,List.flatMap_nil,List.append_nil] at eq
    obtain ⟨chars,ne,n,mv,scan⟩ := signed_sound hd
    specialize eq chars.plain
    refine ⟨n,?_,?_⟩
    · obtain ⟨_,rfl⟩ := hd.form
      exact mv
    · unfold stringToBigInt
      rw [eq]
      generalize d.text = xs at *
      cases xs with
      | nil => contradiction
      | cons c cs => simp [chars.no_base,scan]
  · obtain ⟨d,rfl,hd⟩ := h.only no_sep
    simp only [tree_text,List.flatMap_cons,List.flatMap_nil,List.append_nil] at eq
    obtain ⟨plain,n,mv,scan⟩ := nondecimal_sound hd
    rw [← eq plain] at scan
    refine ⟨Int.ofNat n,?_,(non_decimal (fun _ _ => false) s scan).2⟩
    change integerMV d = _
    obtain ⟨_,rfl⟩ := hd.form
    change (nonDecimalMV _).bind (fun v => some (Int.ofNat v)) = _
    rw [mv]
    rfl

/-- Every derivation of the integer runtime grammar has an MV. Its exact
integer agrees with the scanner on the original UTF-16 code units. -/
theorem bigint_sound (p : RuntimeParse .StringIntegerLiteral s) :
    ∃ n, stringIntegerMV (root p) = some n ∧ stringToBigInt s = some n := by
  obtain ⟨ns,form,h⟩ := Kind.bigint.parsed s p
  change root p = treeOf .StringIntegerLiteral ns at form
  rw [form]
  rcases h with ⟨empty,t⟩ | ⟨body,inner,good,eq⟩
  · exact ⟨0,by simp [treeOf,stringIntegerMV,empty],(empty_or_white (fun _ _ => false) s t).2⟩
  · obtain ⟨n,mv,scan⟩ := bigint_body s good eq
    exact ⟨n,by simp [treeOf,stringIntegerMV,inner,mv],scan⟩

/-- Every scanner success constructs a parse using only generated rules,
including the empty and whitespace-only productions. -/
theorem bigint_complete (s : JSString) (ok : stringToBigInt s = some n) :
    Nonempty (RuntimeParse .StringIntegerLiteral s) := by
  by_cases e : trim s = []
  · exact Kind.bigint.empty_parse s e
  cases non : nonDecimal (trim s) with
  | some m =>
    obtain ⟨plain,reads⟩ := nondecimal_scan non
    exact Kind.bigint.body_parse s plain
      (Reads.always (by change _ ∈ rulesStrIntegerLiteral; exact .tail _ (.head _))
        (reads.asArg no_sep))
  | none =>
    have scanned : signedInteger (trim s) = some n := by
      unfold stringToBigInt at ok
      generalize trim s = xs at *
      cases xs with
      | nil => contradiction
      | cons x xs => simpa [non] using ok
    obtain ⟨plain,reads⟩ := signed_scan scanned
    exact Kind.bigint.body_parse s plain
      (Reads.always (by change _ ∈ rulesStrIntegerLiteral; exact .head _) (reads.asArg no_sep))

theorem bigint_failure_iff (s : JSString) :
    stringToBigInt s = none ↔ ¬ Nonempty (RuntimeParse .StringIntegerLiteral s) := by
  constructor
  · rintro failure ⟨p⟩
    obtain ⟨_,_,success⟩ := bigint_sound p
    rw [failure] at success
    contradiction
  · intro bad
    cases h : stringToBigInt s with
    | none => rfl
    | some _ => exact False.elim (bad (bigint_complete s h))

/-- Equivalence on every ECMAScript String, with no well-formedness
assumption, including precisely the no-parse outcomes. -/
theorem bigint_iff (s : JSString) (result : Option Int) :
    StringToBigInt s result ↔ stringToBigInt s = result := by
  constructor
  · intro h
    cases h with
    | syntaxError bad => exact (bigint_failure_iff s).mpr bad
    | parsed p mv =>
      obtain ⟨_,computed,scan⟩ := bigint_sound p
      exact scan.trans (computed.symm.trans mv)
  · rintro rfl
    cases scan : stringToBigInt s with
    | none => exact .syntaxError ((bigint_failure_iff s).mp scan)
    | some _ =>
      obtain ⟨p⟩ := bigint_complete s scan
      obtain ⟨_,mv,success⟩ := bigint_sound p
      exact .parsed p (mv.trans (success.symm.trans scan))

end Ecma262.Grammar.StringNumeric
