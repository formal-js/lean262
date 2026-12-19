module

public import Ecma262.Runtime.SourceAgreement.Refinements
public import Ecma262.Runtime.SourceRejection.Errors

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement
open Grammar Grammar.ASI Grammar.LexicalAudit Grammar.LexicalDeterminism Conformance SourceCode

private theorem semi_excluded : ¬Spells semi b f := by
  intro hit
  exact (by decide : (59 : CodePoint) ≠ 47) (List.cons.inj hit.1).1

private theorem steps_spelling (steps : Steps c goal args before ts out mask rs) :
    (∃ t ∈ out, Spells t b f) ↔ ∃ t ∈ ts, Spells t b f := by
  induction steps with
  | finish => rfl
  | eof => simp [semi_excluded]
  | copy _ _ ih | insert _ _ ih =>
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,semi_excluded,false_or,ih]

/-- An exact test for the occurrence of a regular expression body and
flags in the source tree, using just its original written tokens. Includes
literals inside subsequently refined cover grammar productions. -/
theorem observed_iff (syn : syntactic goal = true) (p : Text c goal args src tree)
    (b f : Source) : Observed tree b f ↔ ∃ t ∈ tree.span, Spells t b f := by
  cases p with
  | parsed lex parse steps ref =>
    have aligned := (aligned_root syn parse).refines ref
    rw [restored_observed,aligned.observed,←ref.span,root_span,restored_root parse steps ref]
    exact steps_spelling steps

/-- Equal sets of observed body/flags pairs, even when the two syntax
trees and lexical derivations differ. -/
theorem observations_agree (syn : syntactic goal = true) (a : Text c goal args src t)
    (d : Text c goal args src u) (b f : Source) : Observed t b f ↔ Observed u b f := by
  rw [observed_iff syn a,observed_iff syn d,text_span syn a d]

private theorem transfer (syn : syntactic goal = true) (a : Text c goal args src t)
    (d : Text c goal args src u) (bad : ∃ l ∈ regularExpressions t, RegExp.literalEarlyError annexB l) :
    ∃ l ∈ regularExpressions u, RegExp.literalEarlyError annexB l := by
  obtain ⟨l,mem,b,f,matched,error⟩ := bad
  obtain ⟨m,p,h⟩ := (observations_agree syn a d b f).mp ⟨l,mem,matched⟩
  exact ⟨m,p,b,f,h,error⟩

theorem regular_errors_iff (syn : syntactic goal = true) (a : Text c goal args src t)
    (d : Text c goal args src u) (annexB : Bool) :
    (∃ l ∈ regularExpressions t, RegExp.literalEarlyError annexB l) ↔
      ∃ l ∈ regularExpressions u, RegExp.literalEarlyError annexB l :=
  ⟨transfer syn a d,transfer syn d a⟩

/-- A separate agreement hypothesis for regular expression early errors
is unnecessary, for all Script, Module and eval sources. -/
theorem regular_expression_agreement (ok : Accepted entry features src t)
    (a : RefinedText (entry.config features) entry.goal [] src u) :
    ∀ l ∈ regularExpressions u, ¬RegExp.literalEarlyError features.annexB l := by
  intro l mem bad
  have syn : syntactic entry.goal = true := by cases entry <;> rfl
  obtain ⟨m,p,error⟩ := transfer syn a.text ok.parsed.text ⟨l,mem,bad⟩
  have valid : SourceSuccess.patterns features.annexB t := ok.patterns.2
  exact RegExp.literal_disjoint features.annexB error
    (SourceRejection.patterns_checked valid m p)

/-- No actual literal token in an ASI parse can fail body/flags extraction. -/
theorem literal_extracted (syn : syntactic goal = true) (p : Text c goal args src tree)
    (mem : l ∈ regularExpressions tree) : ∃ b f, RegExp.literalText l = some (b,f) := by
  cases read : RegExp.literalText l with
  | some pair => exact ⟨pair.1,pair.2,rfl⟩
  | none =>
    cases p with
    | parsed _ parse _ ref =>
      have ok := (aligned_root syn parse).refines ref
      exact False.elim (ok.extracted ((restored_reading _ _ _).mp ⟨l,mem,read⟩))

private theorem valid_transfer (syn : syntactic goal = true) (a : Text c goal args src t)
    (d : Text c goal args src u) (ok : SourceSuccess.patterns annexB t) :
    SourceSuccess.patterns annexB u := by
  apply SourceSuccess.pattern_coverage
  intro l mem
  obtain ⟨b,f,read⟩ := literal_extracted syn d mem
  obtain ⟨m,p,h⟩ := (observations_agree syn d a b f).mp ⟨l,mem,read⟩
  obtain ⟨x,y,matched,valid⟩ := SourceRejection.patterns_checked ok m p
  exact ⟨x,y,read.trans (h.symm.trans matched),valid⟩

/-- Transfer positive validation directly, without any assumption that
a failed validation is necessarily a syntax error. -/
theorem patterns_iff (syn : syntactic goal = true) (a : Text c goal args src t)
    (d : Text c goal args src u) (annexB : Bool) :
    SourceSuccess.patterns annexB t ↔ SourceSuccess.patterns annexB u :=
  ⟨valid_transfer syn a d,valid_transfer syn d a⟩

theorem accepted_patterns (ok : Accepted entry features src t)
    (a : RefinedText (entry.config features) entry.goal [] src u) :
    SourceSuccess.patterns features.annexB u :=
  valid_transfer (by cases entry <;> rfl) ok.parsed.text a.text ok.patterns.2

/-- Evaluate the regular-expression part of acceptance just once, on
any one parsed tree. All remaining alternatives need only the ordinary
early-error check. The anchor itself need not pass that check. -/
theorem acceptance_iff {entry : Entry} {features : Features}
    (anchor : Text (entry.config features) entry.goal [] src t) :
    (∃ u, Accepted entry features src u) ↔ SourceSuccess.patterns features.annexB t ∧
      ∃ u, RefinedText (entry.config features) entry.goal [] src u ∧ check entry features u = .ok () := by
  have syn : syntactic entry.goal = true := by cases entry <;> rfl
  constructor
  · rintro ⟨u,ok⟩
    exact ⟨valid_transfer syn ok.parsed.text anchor ok.patterns.2,u,ok.parsed,ok.errors⟩
  · rintro ⟨valid,u,p,checked⟩
    exact ⟨u,SourceSuccess.accepted p checked (valid_transfer syn anchor p.text valid)⟩

private theorem readable_transfer (syn : syntactic goal = true) (a : Text c goal args src t)
    (d : Text c goal args src u) (read : ∀ l ∈ regularExpressions t, RegExp.readable l = true) :
    ∀ l ∈ regularExpressions u, RegExp.readable l = true := by
  intro l mem
  obtain ⟨b,f,matched⟩ := literal_extracted syn d mem
  obtain ⟨m,p,h⟩ := (observations_agree syn d a b f).mp ⟨l,mem,matched⟩
  simpa only [RegExp.readable,matched,h] using read m p

theorem readable_iff (syn : syntactic goal = true) (a : Text c goal args src t)
    (d : Text c goal args src u) :
    (∀ l ∈ regularExpressions t, RegExp.readable l = true) ↔
      ∀ l ∈ regularExpressions u, RegExp.readable l = true :=
  ⟨readable_transfer syn a d,readable_transfer syn d a⟩

/-- Literal text occurs contiguously in the original source, even across
ASI, supplemental parses and discarded leading and trailing trivia. -/
theorem literal_substring (syn : syntactic goal = true) (a : Text c goal args src t)
    (hit : Observed t b f) :
    ∃ left right : Source, src = left ++ 47 :: (b ++ 47 :: (f ++ right)) := by
  obtain ⟨l,mem,spelling,_⟩ := (observed_iff syn a b f).mp hit
  obtain ⟨before,after,split⟩ := List.append_of_mem mem
  obtain ⟨trailing,all⟩ := a.reconstruct
  refine ⟨rawTokens before ++ l.leading,rawTokens after ++ trailing,?_⟩
  rw [←all,split]
  simp [rawTokens,spelling]

theorem literal_lengths (syn : syntactic goal = true) (a : Text c goal args src t)
    (hit : Observed t b f) :
    (b.flatMap UTF16.encode).length + (f.flatMap UTF16.encode).length + 2 ≤
      (src.flatMap UTF16.encode).length := by
  obtain ⟨left,right,rfl⟩ := literal_substring syn a hit
  simp only [List.flatMap_append,List.flatMap_cons,List.length_append]
  have slash : (UTF16.encode 47).length = 1 := rfl
  omega

/-- The representability condition required in non-Unicode mode follows
from a UTF-16 string source. There is no length premise on general Text. -/
theorem readable_of_length (syn : syntactic goal = true) (a : Text c goal args src t)
    (bound : (src.flatMap UTF16.encode).length < 2^53) :
    ∀ l ∈ regularExpressions t, RegExp.readable l = true := by
  intro l mem
  obtain ⟨b,f,matched⟩ := literal_extracted syn a mem
  have size := literal_lengths (b := b) (f := f) syn a ⟨l,mem,matched⟩
  have fits : (b.flatMap UTF16.encode).length < 2^53 := by omega
  simp only [RegExp.readable,RegExp.patternInRange,matched,Bool.or_eq_true,decide_eq_true_eq]
  exact .inr (.inr fits)

/-- Both CodePointsToString operations used when a literal is evaluated
succeed on every parse of an ECMAScript String. This includes isolated
UTF-16 surrogates, by the scanner's round-trip theorem. -/
theorem string_source {s : JSString} (syn : syntactic goal = true)
    (a : Text c goal args (UTF16.stringToCodePoints s) t) :
    ∀ l ∈ regularExpressions t, RegExp.readable l = true ∧
      ∃ pattern flags, l.regExpLiteral = some (pattern,flags) := by
  have same : (UTF16.stringToCodePoints s).flatMap UTF16.encode = s.val := by
    simpa [UTF16.stringToCodePoints,List.flatMap_map,Function.comp_def] using UTF16.scan_roundtrip s.val
  have bound : ((UTF16.stringToCodePoints s).flatMap UTF16.encode).length < 2^53 := by
    rw [same]; exact s.property
  intro l mem
  refine ⟨readable_of_length syn a bound l mem,?_⟩
  obtain ⟨b,f,matched⟩ := literal_extracted syn a mem
  have size := literal_lengths (b := b) (f := f) syn a ⟨l,mem,matched⟩
  have left : (b.flatMap UTF16.encode).length < 2^53 := by omega
  have right : (f.flatMap UTF16.encode).length < 2^53 := by omega
  simp only [Node.regExpLiteral,matched,Bind.bind,Option.bind,fromUnits,dite_eq_left left,dite_eq_left right]
  exact ⟨_,_,rfl⟩

end Ecma262.Runtime.SourceAgreement
