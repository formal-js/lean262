module

public import Ecma262.Runtime.DynamicEarlyAuditBody

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.Cuts.Boundaries
open Grammar SourceCode ASI UTF16
open TokenAudit.FastPunctuation

variable {c : Config} {k : DynamicKind} {xs : List Node} {out : Grammar.Stream}
    {params : List JSString} {text : JSString} {pm bm : List Bool}
    {shape : RawShape c k out xs} {s : DynamicSource k params text}

/-- The space is read in a noninitial lexical goal. In particular the
Annex B initial HTML-close-comment alternative cannot extend it. After
that step, no lexical trivia production starts with a left brace. -/
private theorem brace_leading
    (lex : Lexed c g args prev false [] gs (32 :: 123 :: src) (t :: ts) marks) :
    t.leading = [32] := by
  cases gs with
  | nil => cases lex
  | cons rt gs =>
    cases rt
    have next := ((TriviaAudit.whitespace (by rw [FormatControls.white_iff]; decide)
      (by simp)).mp lex).2.scan
    generalize eq : t :: ts = actual at next
    cases next with
    | discard _ skip _ =>
      have guard : Safe .regexp 123 src := safe (by decide) rfl
      exact (keep guard skip).elim
    | emit =>
      cases eq
      rfl

variable (cuts : Boundaries shape s pm bm)
    (position : rawTokens (written pm shape.params) ++ shape.right.leading =
      stringToCodePoints s.joined ++ [10])
include cuts position

private theorem after_paren :
    shape.openBrace.leading ++ 123 :: shape.observedBody bm =
      32 :: 123 :: stringToCodePoints s.bodyParse := by
  have eq := cuts.barrier
  rw [position] at eq
  simp only [List.append_assoc,List.cons_append,List.nil_append,List.append_cancel_left_eq,
    List.cons.injEq,true_and] at eq
  exact eq.symm

/-- Agreement on the position of the right parenthesis forces the exact
leading trivia on the next token. This uses the actual residual scanner
rather than assuming there are no braces inside inter-token comments. -/
theorem opening_space : shape.openBrace.leading = [32] := by
  obtain ⟨gs,lex⟩ := cuts.right.after
  have start : shape.openBrace.text = [123] := congrArg Token.text cuts.opening_token
  have stop : shape.closeBrace.text = [125] := congrArg Token.text cuts.closing_token
  have eq : rawTokens (shape.openBrace :: (written bm shape.body ++ [shape.closeBrace])) =
      32 :: 123 :: (stringToCodePoints s.bodyParse ++ [125]) := by
    simpa only [rawTokens,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,RawShape.observedBody,start,stop,List.append_assoc,List.cons_append,
      List.nil_append] using congrArg (· ++ [125]) (after_paren cuts position)
  rw [eq] at lex
  exact brace_leading lex

theorem canonical_opening : shape.openBrace = ⟨[123],false,[32]⟩ := by
  have token := cuts.opening_token
  rw [cuts.opening_space position] at token
  exact token

theorem observed_body : shape.observedBody bm = stringToCodePoints s.bodyParse := by
  have eq := after_paren cuts position
  rw [cuts.opening_space position] at eq
  exact (List.cons.inj (List.cons.inj eq).2).2

end Ecma262.Runtime.DynamicEarlyAudit.Cuts.Boundaries
