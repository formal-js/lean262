module

public import Ecma262.Grammar.HTMLComments.Block

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.HTMLComments
open TriviaAudit FormatControls

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {c : Config} {g : Goal} {src chunk rest tail : Source} {p : CodePoint}
  {nt : NT} {a : Atom} {body : List Atom}

private theorem nonwhite (web : Web c) (w : White p) :
    ParseFailure.Closed c [.Comment,.MultiLineComment,.SingleLineComment,
      .SingleLineHTMLOpenComment,.SingleLineHTMLCloseComment,.SingleLineDelimitedComment,
      .LineTerminator,.LineTerminatorSequence,.HashbangComment,.NumericLiteral,
      .DecimalLiteral,.NonDecimalIntegerLiteral,.DecimalBigIntegerLiteral,
      .DecimalIntegerLiteral,.BinaryIntegerLiteral,.OctalIntegerLiteral,.HexIntegerLiteral,
      .DecimalDigit,.NonZeroDigit,.LegacyOctalIntegerLiteral,.NonOctalDecimalIntegerLiteral] p := by
  let blanks : Source := [9,11,12,32,160,5760,8192,8193,8194,8195,8196,8197,8198,
    8199,8200,8201,8202,8239,8287,12288,65279]
  have eq : whitePoints = blanks.map Fin.val := rfl
  have m := (white_iff p).mp w
  rw [eq,List.mem_map] at m
  obtain ⟨q,m,h⟩ := m
  cases Fin.ext h
  refine (List.all_eq_true (l := blanks)).mp ?_ p m
  rcases c with ⟨a,b,_⟩; cases a <;> cases b <;> first | contradiction | rfl

private theorem white_or_html (web : Web c) (w : White p)
    (read : lexical c Goal.initial.nt (p::src) rest) :
    rest = src ∨ lexical c .HTMLCloseComment (p::src) rest := by
  rcases white_trivia (g := .initial) w read with blank|lt|comment|hash|html
  · exact .inl ((white_lexical c p src rest).mp blank).2
  · exact False.elim (ParseFailure.Closed.noLexical (nonwhite web w) (by decide) lt)
  · exact False.elim (ParseFailure.Closed.noLexical (nonwhite web w) (by decide) comment)
  · exact False.elim (ParseFailure.Closed.noLexical (nonwhite web w) (by decide) hash)
  · exact .inr html

private theorem initial_clean (web : Web c) (hit : lexical c .HTMLCloseComment src rest)
    (stop : EndLine rest) :
    (∀ tail, lexical c Goal.initial.nt src tail → rest.length ≤ tail.length) ∧
      ¬lexical c .NumericLiteral src rest := by
  obtain ⟨pre,content,eq,⟨white,comments,rfl,spaces,bs⟩,no⟩ := (closing web).mp hit
  cases white with
  | cons p ps =>
    rw [eq] at hit ⊢
    have w := spaces _ (.head _)
    refine ⟨?_,ParseFailure.Closed.noLexical (nonwhite web w) (by decide)⟩
    intro tail read
    rcases white_or_html web w read with rfl|html
    · simp; omega
    · exact close_limit web stop hit html
  | nil =>
    cases bs with
    | nil =>
      rw [eq]
      have step := close_longest web no stop
      exact ⟨step.maximal,fun num => ParseFailure.Closed.noLexical
        (mark_closed c (.inr rfl)) (by decide) num⟩
    | @more first ws more clean ok _ _ =>
      simp only [List.nil_append,List.cons_append,List.append_assoc] at eq
      rw [eq] at hit ⊢
      have b : Block _ (ws ++ (more ++ 45::45::62::(content ++ rest))) false :=
        ⟨first,rfl,ok,clean⟩
      refine ⟨?_,ParseFailure.Closed.noLexical (slashClosed c) (by decide)⟩
      intro tail read
      rcases slash_cases web (g := .initial) read with ⟨after,other,_⟩|flat|close|rfl
      · exact False.elim (Bool.false_ne_true (b.unique other).2)
      · rw [← (b.unique flat).1]; simp; omega
      · exact close_limit web stop hit close
      · simp; omega

/-- Even an arbitrary initial run of whitespace and same-line
delimited comments is part of this one input element if followed
by `-->`. The proof compares the candidate with every alternative. -/
theorem initial_longest (web : Web c) (hit : lexical c .HTMLCloseComment (chunk ++ rest) rest)
    (stop : EndLine rest) : Longest c .initial (chunk ++ rest) chunk rest := by
  obtain ⟨bound,no⟩ := initial_clean web hit stop
  refine ⟨rfl,?_,initial web hit,bound,fun h => False.elim (no h)⟩
  obtain ⟨pre,text,eq,_⟩ := (closing web).mp hit
  intro empty
  have h := congrArg List.length eq
  simp [empty] at h
  omega

end Ecma262.Grammar.HTMLComments
