module

public import Ecma262.Grammar.TokenAudit.Common

@[expose] public section

/-! Exclusion of every competitor to a question-mark punctuator in every
lexical goal. Closure includes the optional prefixes in HTMLCloseComment. -/

namespace Ecma262.Grammar.TokenAudit.Question

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def excluded : List NT :=
  [.WhiteSpace,.LineTerminator,.Comment,.MultiLineComment,.SingleLineComment,
   .SingleLineHTMLOpenComment,.SingleLineHTMLCloseComment,.SingleLineDelimitedComment,
   .LineTerminatorSequence,.WhiteSpaceSequence,.SingleLineDelimitedCommentSequence,
   .HTMLCloseComment,.HashbangComment,.RegularExpressionLiteral,.DivPunctuator,
   .RightBracePunctuator,.TemplateSubstitutionTail,.TemplateMiddle,.TemplateTail,
   .PrivateIdentifier,.Template,.NoSubstitutionTemplate,.TemplateHead,.IdentifierName,
   .IdentifierStart,.IdentifierStartChar,.UnicodeIDStart,.StringLiteral,.NumericLiteral,
   .DecimalLiteral,.DecimalBigIntegerLiteral,.NonDecimalIntegerLiteral,.LegacyOctalIntegerLiteral,
   .DecimalIntegerLiteral,.NonOctalDecimalIntegerLiteral,.DecimalDigit,.NonZeroDigit,
   .BinaryIntegerLiteral,.OctalIntegerLiteral,.HexIntegerLiteral]

def blocked : List Atom → Bool
  | .chars (n :: _) :: _ => n != 63
  | .char k :: _ => !k.accepts 63
  | .call nt _ :: _ => excluded.contains nt
  | .opt (.call nt _) :: rest => excluded.contains nt && blocked rest
  | _ => false

def closed (c : Config) := excluded.all fun nt =>
  (productions c nt).all fun r => blocked r.rhs

theorem closure (c : Config) : closed c = true := by
  rcases c with ⟨_|_,_|_,s,u,n,k⟩ <;> rfl

theorem impossible (d : Derivation c (productions c) env body ts rest) :
    blocked body → ∀ more, ts = ⟨[63],false,[]⟩ :: more → False := by
  induction d with
  | chars eq _ _ =>
    intro block more h
    subst_vars
    rename_i ps _ _
    cases ps with
    | nil => contradiction
    | cons q qs =>
      change (⟨[q],false,[]⟩ : Token) :: _ = _ at h
      obtain rfl : q = 63 := by simpa using congrArg (fun t : Token => t.text) (List.cons.inj h).1
      contradiction
  | char ok _ _ =>
    intro block more h
    simp only [List.cons.injEq,Token.mk.injEq] at h
    obtain ⟨⟨eq,_,_⟩,_⟩ := h
    cases eq.1
    simp [blocked,ok] at block
  | call rule _ _ _ _ ih _ =>
    intro block more h
    have mem := List.contains_iff_mem.mp (show excluded.contains _ = true from block)
    exact ih (List.all_eq_true.mp (List.all_eq_true.mp (closure c) _ mem) _ rule) more h
  | skip _ ih =>
    intro block
    rename_i a _
    cases a <;> try contradiction
    exact ih (Bool.and_eq_true_iff.mp block).2
  | take _ ih =>
    intro block
    rename_i a
    cases a <;> try contradiction
    exact ih (Bool.and_eq_true_iff.mp block).1
  | _ => intro block; contradiction

variable {c : Config} {g : Goal} {tail rest : Source}

theorem no (h : n ∈ excluded) : ¬lexical c n (63 :: tail) rest := by
  rintro ⟨d⟩
  exact impossible d (List.contains_iff_mem.mpr h) (input tail) rfl

theorem keep : ¬trivia c (63 :: tail) rest := by
  rintro (h|h|h|h|h) <;> exact no (by decide) h

theorem only : lexical c g.nt (63 :: tail) rest ↔ lexical c .Punctuator (63 :: tail) rest := by
  rw [token_iff keep]
  constructor
  · rintro ⟨n,m,h⟩
    rcases List.mem_append.mp m with a|b
    · simp only [common,List.mem_cons,List.not_mem_nil] at a
      rcases a with rfl|rfl|rfl|rfl|rfl|rfl|bad
      all_goals first | exact h | contradiction | exact (no (by decide) h).elim
    · have all : ∀ goal : Goal, (extra goal).all excluded.contains = true := by
        intro goal; cases goal <;> rfl
      exact (no (List.contains_iff_mem.mp (List.all_eq_true.mp (all _) n b)) h).elim
  · intro h
    exact ⟨.Punctuator,List.mem_append.mpr (.inl (by decide)),h⟩

end Ecma262.Grammar.TokenAudit.Question
