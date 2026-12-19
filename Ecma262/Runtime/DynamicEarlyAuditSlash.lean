module

public import Ecma262.Runtime.DynamicEarlyAuditSlashSyntax
public import Ecma262.Grammar.TriviaAudit.Slash
public import Ecma262.Grammar.TokenAudit.FastPunctuation.Spelling

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.Slash
open Grammar ASI LexicalAudit

variable {c : Config} {g goal : NT} {args : List Argument} {t u : Token}
    {left right out original : Grammar.Stream} {tail : Source}

private theorem Valid.later (v : Valid (t :: out)) : Valid out :=
  fun left u rest eq => v (t :: left) u rest (congrArg (t :: ·) eq)

private theorem front (v : Valid (t :: out))
    (steps : Steps c g params before original out marks rs)
    (eq : original = u :: right) (slash : t.text = [47]) (star : u.text = 42 :: tail) : False := by
  have first := v [] t out rfl slash
  subst original
  cases steps with
  | copy => exact (first _ _ rfl).1 _ star
  | insert => exact (first _ _ rfl).2 rfl

private theorem pair (v : Valid out) (steps : Steps c g params before original out marks rs)
    (eq : original = left ++ t :: u :: right)
    (slash : t.text = [47]) (star : u.text = 42 :: tail) : False := by
  induction steps generalizing left with
  | finish | eof => simp at eq
  | copy _ next ih =>
    cases left with
    | nil => cases eq; exact front v next rfl slash star
    | cons => exact ih v.later (List.cons.inj eq).2
  | insert _ next ih =>
    cases left with
    | nil => cases eq; exact front v.later next rfl slash star
    | cons => exact ih v.later.later (List.cons.inj eq).2

/-- Applies to the original token stream, with no restriction on
leading trivia. Inserting a semicolon between the two tokens cannot
help because a semicolon cannot be the divisor either. -/
theorem adjacent (syn : syntactic goal = true) (p : Parse c goal args out)
    (steps : Steps c g params before original out marks rs)
    (eq : original = left ++ t :: u :: right)
    (slash : t.text = [47]) (star : u.text = 42 :: tail) : False :=
  pair (syntax_valid syn p) steps eq slash star

/-- An asterisk cannot start trivia. This holds for every lexical goal,
including the initial one with Annex B HTML comments enabled. -/
theorem star_token (scan : Scan c first pending gs (42 :: tail) original) :
    ∃ u more rest, original = u :: more ∧ u.leading = pending ∧ u.text = 42 :: rest := by
  cases scan with
  | discard _ skip _ =>
    have guard : TokenAudit.FastPunctuation.Safe .div 42 tail :=
      TokenAudit.FastPunctuation.safe (by decide) rfl
    exact (TokenAudit.FastPunctuation.keep guard skip).elim
  | @emit _ _ _ _ chunk _ _ _ _ step _ _ =>
    have eq := step.parts
    cases chunk with
    | nil => exact (step.nonempty rfl).elim
    | cons x xs =>
      obtain ⟨rfl,_⟩ := List.cons.inj eq
      exact ⟨_,_,_,rfl,rfl,rfl⟩

/-- At a successfully parsed scan position beginning with slash-star
the scanner cannot emit a token. Even if the unextended source contains
no matching terminator, recognizing the bare division punctuator would
leave a forbidden next token. -/
theorem forced (syn : syntactic goal = true)
    (tailScan : Scan c false [] gs rest more) (p : Parse c goal args out)
    (steps : Steps c g params before
      (left ++ ⟨chunk,containsLT pending,pending⟩ :: more) out marks rs)
    (step : Longest c lexGoal (47 :: 42 :: tail) chunk rest)
    (keep : ¬trivia c (47 :: 42 :: tail) rest) : False := by
  rcases TriviaAudit.slash (.inl rfl) step.recognized with comment|html|residual
  · exact keep (.inr (.inr (.inl comment)))
  · exact keep (.inr (.inr (.inr (.inr html))))
  · subst rest
    have eq : chunk = [47] := List.append_cancel_right step.parts.symm
    obtain ⟨u,after,xs,rfl,_,star⟩ := star_token tailScan
    exact adjacent syn p steps rfl eq star


/-- Recover the actual discard transition, preserving the goal bits,
pending trivia, and the rest of the ASI scanner witness. -/
theorem discarded (syn : syntactic goal = true) (p : Parse c goal args out)
    (steps : Steps c g params before (left ++ original) out marks rs)
    (lex : Lexed c outer flags prev first pending gs (47 :: 42 :: tail) original ms) :
    ∃ r q rem chunk rest, gs = (r,q) :: rem ∧
      lexicalContext c outer flags prev first r q ∧
      Longest c (chooseGoal first r q) (47 :: 42 :: tail) chunk rest ∧
      trivia c (47 :: 42 :: tail) rest ∧
      Lexed c outer flags prev false (pending ++ chunk) rem rest original ms := by
  cases lex with
  | discard ctx step skip next => exact ⟨_,_,_,_,_,rfl,ctx,step,skip,next⟩
  | emit _ _ step keep next => exact (forced syn next.scan p steps step keep).elim

end Ecma262.Runtime.DynamicEarlyAudit.Slash
