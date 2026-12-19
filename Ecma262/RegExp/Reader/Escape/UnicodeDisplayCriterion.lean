module

public import Ecma262.RegExp.Reader.Escape.UnicodeDisplayInverse

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.UnicodeDisplay
open Grammar Respell
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ts start rest : Grammar.Stream} {ρ : Env} {ps : Source}

private theorem spans {left right flags cs ns e f g} {qs : Source}
    (value : bodyText (.production .RegularExpressionLiteral start e
      [.terminal left,.production .RegularExpressionBody (input qs) f cs,
       .terminal right,.production .RegularExpressionFlags flags g ns]) = some ps)
    (pass : Valid .first (qs.map Fin.val) .outside) :
    visible ps = true ∧ walk .first (ps.map Fin.val) = .outside := by
  simp only [bodyText,literalText,lexicalLiteralText,Mixed.Printed.source_text,bind,Option.bind,pure,
    guard,Option.map] at value
  by_cases a : (sourceText left == [47] && sourceText right == [47]) = true
  case neg => rw [ite_eq_right a] at value;contradiction
  rw [ite_eq_left a] at value
  by_cases b : (!qs.isEmpty && sourceText start == [47] ++ qs ++ [47] ++ sourceText flags) = true
  case neg => rw [ite_eq_right b] at value;contradiction
  rw [ite_eq_left b] at value
  change some qs = some ps at value
  cases Option.some.inj value
  exact ⟨Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp b).1,pass.1⟩,pass.2⟩

private theorem extract {e : Env}
    (d : Chart.D {} ρ [.chars [47],.call .RegularExpressionBody [],.chars [47],
      .call .RegularExpressionFlags []] ts rest)
    (eq : bodyText (.production .RegularExpressionLiteral start e d.forest) = some ps) :
    visible ps = true ∧ walk .first (ps.map Fin.val) = .outside := by
  cases d with
  | chars _ first =>
    cases first with
    | @call _ r _ _ part suffix _ _ mem _ sub _ next =>
      change r ∈ rulesRegularExpressionBody at mem
      cases List.mem_singleton.mp mem
      obtain ⟨qs,span,_⟩ := Trailing.NoLine.sound sub rfl
      cases List.append_cancel_right span
      have pass := Literal.sound (s := .first) (t := .outside) sub rfl
      rw [List.append_cancel_right sub.forest_span,AnnexAudit.Priority.spelled] at pass
      cases next with
      | chars _ after =>
        cases after with
        | call _ _ _ _ ending =>
          cases ending
          simp only [Derivation.forest] at eq
          exact spans eq pass

theorem body_visible (d : Parse {} .RegularExpressionLiteral [] start)
    (eq : bodyText (root d) = some ps) :
    visible ps = true ∧ walk .first (ps.map Fin.val) = .outside := by
  cases d with
  | call mem _ sub _ next =>
    cases next
    change _ ∈ rulesRegularExpressionLiteral at mem
    cases List.mem_singleton.mp mem
    exact extract sub eq

theorem necessary {source flags : JSString} (ok : Escape.literal source flags) :
    visible (UTF16.stringToCodePoints source) := by
  obtain ⟨d,eq,_⟩ := ok
  exact (body_visible d eq).1

/-- Exact for all modes, even for strings with no Pattern parse. -/
def printableBody (xs : Source) : Bool :=
  visible xs && decide (walk .first (xs.map Fin.val) = .outside)

theorem all_literal_iff {source flags : JSString} (valid : validFlags flags = true) :
    Escape.literal source flags ↔ printableBody (UTF16.stringToCodePoints source) = true := by
  rw [printableBody,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨d,eq,_⟩
    exact body_visible d eq
  · rintro ⟨pass,closed⟩
    exact Printable.lexical (printable (by rw [Closed,closed];simp) pass) valid

/-- The exact lexical boundary on any spelling whose Pattern parse
guarantees the initial and final structural states. -/
theorem literal_iff {source flags : JSString} (complete : Closed (UTF16.stringToCodePoints source))
    (valid : validFlags flags = true) :
    Escape.literal source flags ↔ visible (UTF16.stringToCodePoints source) = true :=
  ⟨necessary,fun ok => Printable.lexical (printable complete ok) valid⟩

end Ecma262.RegExp.Reader.UnicodeDisplay
