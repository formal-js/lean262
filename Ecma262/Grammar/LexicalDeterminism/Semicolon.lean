module

public import Ecma262.Grammar.LexicalDeterminism.Transfer

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.LexicalDeterminism
open ASI LexicalAudit

private def excluded : List NT :=
  [.BinaryIntegerLiteral,.BooleanLiteral,.DecimalBigIntegerLiteral,.DecimalDigit,
   .DecimalIntegerLiteral,.DecimalLiteral,.HexIntegerLiteral,.IdentifierName,
   .IdentifierStart,.IdentifierStartChar,.LegacyOctalIntegerLiteral,
   .NoSubstitutionTemplate,.NonDecimalIntegerLiteral,.NonOctalDecimalIntegerLiteral,
   .NonZeroDigit,.NullLiteral,.NumericLiteral,.OctalIntegerLiteral,.PrivateIdentifier,
   .RegularExpressionLiteral,.StringLiteral,.TemplateHead,.TemplateMiddle,
   .TemplateTail,.UnicodeIDStart]

set_option maxRecDepth 8192 in
private theorem closed (c : Config) : ParseFailure.Closed c excluded 59 := by rfl

private theorem semi_excluded (ok : syntaxAtoms (.token nt args) = true)
    (d : Derivation c (productions c) ρ [.call nt args] (input semi.text) []) : False := by
  have member : nt ∈ excluded := by
    simp only [syntaxAtoms,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact ParseFailure.Closed.noStart (closed c) d (List.contains_iff_mem.mpr member)
    (t := ⟨[59],false,[]⟩) (tail := []) (suffix := []) rfl rfl

private theorem semi_reaches (d : Reaches c semi rest env parent body before role gap kind)
    (h : body.all syntaxAtoms = true) : kind = none := by
  induction d with
  | word => rfl
  | token lex =>
    obtain ⟨d⟩ := lex
    exact False.elim (semi_excluded (Bool.and_eq_true_iff.mp h).1 d)
  | prior _ _ ih => exact ih (Bool.and_eq_true_iff.mp h).2
  | take _ ih =>
    have ok := (Bool.and_eq_true_iff.mp h).1
    exact ih (by simpa [syntaxAtoms] using ok)
  | call rule _ _ _ ih =>
    exact ih (Bool.and_eq_true_iff.mp (syntax_rule (Bool.and_eq_true_iff.mp h).1 rule)).1
  | restricted _ ih =>
    have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1
    exact ih (by simpa using ok)

/-- A real path to a semicolon cannot use an italic lexical token.
Its role is therefore available in the mandatory-insertion query, even
when the continuation contains other inserted semicolons. -/
theorem semi_path (syn : syntactic goal = true)
    (paths : Chart.Failure.Paths c goal args before (semi :: output) (role :: rs)) (right : Stream) :
    atToken c goal args before semi right role false none := by
  obtain ⟨kind,d⟩ := paths.first
  have eq : kind = none := semi_reaches d (by simpa [syntaxAtoms] using syn)
  cases eq
  exact token_transport syn d (stable_semi _ _)

theorem restricted_forces (syn : syntactic goal = true)
    (paths : Chart.Failure.Paths c goal args before (semi :: output) (role :: rs))
    (site : restrictedToken c goal args before t raw)
    (permit : insertSemicolon role (.restricted t.lineBefore) = true)
    (h : Stable t raw right) : mandatory c goal args before t right := by
  have line := (Bool.and_eq_true_iff.mp permit).2
  refine ⟨line,restriction_transport syn site h,role,semi_path syn paths _,?_⟩
  exact (show t.lineBefore = true from line) ▸ permit

end Ecma262.Grammar.LexicalDeterminism
