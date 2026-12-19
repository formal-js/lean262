module

public import Ecma262.Runtime.DynamicEarlyAuditEnds
public import Ecma262.Grammar.HTMLComments.Line
public import Ecma262.Grammar.TriviaAudit.Spacing
public import Ecma262.Grammar.TokenAudit.FastPunctuation.Search

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.Joined
open Grammar ASI LexBoundary TokenAudit.FastPunctuation

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {c : Config} {g : NT} {args : List Argument} {prev pre post src : Grammar.Stream}
    {pending joined rest : Source} {gs : List (Bool × Bool)} {ms : List Bool} {t : Token}

private theorem close_safe (goal : Goal) (rest : Source) : Safe goal 41 rest :=
  safe (by decide) rfl

theorem close (c : Config) (goal : Goal) (rest : Source) :
    Longest c goal (41 :: rest) [41] rest := by
  have one : best (41 :: rest) (bucket 41) = 1 := rfl
  have found := longest (close_safe goal rest) (fun h => (by decide : (41 : CodePoint) ≠ 63) h.1) (by rw [one]; decide) (c := c)
  rw [one] at found
  exact found

/-- In Annex B an LF can begin a longer HTML-like close comment.
Here the line terminator sequence is exactly LF and the immediately
following right parenthesis cannot start the comment's second part. -/
theorem line (c : Config) (goal : Goal) (rest : Source) :
    Longest c goal (10 :: 41 :: rest) [10] (41 :: rest) := by
  by_cases web : TriviaAudit.Web c
  · apply (HTMLComments.plain_line web goal (by decide)).mpr
    intro tail hit
    obtain ⟨mid,seq,com⟩ := (HTMLComments.line_close web).mp hit
    rcases TriviaAudit.sequence.mp seq with ⟨_,e,_⟩|bad
    · obtain ⟨_,rfl⟩ := List.cons.inj e
      exact keep (close_safe goal rest) (.inr (.inr (.inr (.inr com))))
    · exact (by decide : (10 : CodePoint) ≠ 13) (List.cons.inj bad).1
  · exact TriviaAudit.ordinary_line c goal web (by decide) _

/-- The exact outer goal sequence at the LF and ')' positions. The
mask and augmented token prefix count insertions before all earlier
tokens. A possible insertion at ')' is kept separate. -/
def Resume (c : Config) (g : NT) (args : List Argument) (prev : Grammar.Stream)
    (gs : List (Bool × Bool)) (rest : Source) (ms : List Bool)
    (pre : Grammar.Stream) (t : Token) (post : Grammar.Stream) : Prop :=
  ∃ out bits ins more prior lf rt rem lead,
    Cuts.Mask out bits ∧ written bits out = pre ∧
    ms = bits ++ (emitMask ins ++ more) ∧ gs = prior ++ lf :: rt :: rem ∧
    t.leading = lead ++ [10] ∧
    Lexed c g args (prev ++ out) false lead (lf :: rt :: rem) (10 :: 41 :: rest)
      (t :: post) (emitMask ins ++ more) ∧
    Lexed c g args (prev ++ out) false t.leading (rt :: rem) (41 :: rest)
      (t :: post) (emitMask ins ++ more) ∧
    Lexed c g args (prev ++ (out ++ emitTokens ins t)) false [] rem rest post more

private theorem Resume.discard (hit : Resume c g args prev gs rest ms pre t post) (rt') :
    Resume c g args prev (rt' :: gs) rest ms pre t post := by
  obtain ⟨out,bits,ins,more,prior,lf,rt,rem,lead,mask,w,m,rfl,e,h⟩ := hit
  exact ⟨out,bits,ins,more,rt' :: prior,lf,rt,rem,lead,mask,w,m,rfl,e,h⟩

private theorem Resume.emit {i : Bool} {x : Token}
    (hit : Resume c g args (prev ++ emitTokens i x) gs rest ms pre t post) (rt') :
    Resume c g args prev (rt' :: gs) rest (emitMask i ++ ms) (x :: pre) t post := by
  obtain ⟨out,bits,ins,more,prior,lf,rt,rem,lead,mask,rfl,rfl,rfl,e,a,b,d⟩ := hit
  refine ⟨emitTokens i x ++ out,emitMask i ++ bits,ins,more,rt' :: prior,
    lf,rt,rem,lead,?_,?_,(List.append_assoc ..).symm,rfl,e,?_,?_,?_⟩
  · cases i
    · exact .copy mask
    · exact .insert mask
  · cases i <;> rfl
  · rwa [← List.append_assoc]
  · rwa [← List.append_assoc]
  · simpa only [List.append_assoc] using d


private theorem boundary (lex : Lexed c g args prev false pending gs
    (10 :: 41 :: rest) src ms) :
    ∃ t post, src = t :: post ∧ t.text.map Fin.val = [41] ∧
      t.leading = pending ++ [10] ∧ t.lineBefore = true ∧
      Resume c g args prev gs rest ms [] t post := by
  cases gs with
  | nil => cases lex
  | cons lf rem =>
    obtain ⟨r,s⟩ := lf
    have next := ((TriviaAudit.discard (line c (chooseGoal false r s) rest)
      (.inr (.inl (TriviaAudit.line.mpr ⟨10,rfl,by decide⟩)))).mp lex).2
    cases next with
    | discard _ step skip _ =>
      obtain ⟨rfl,rfl⟩ := (close c _ rest).unique step
      exact (keep (close_safe .div rest) skip).elim
    | @emit i _ _ a b _ _ _ _ _ _ _ ctx probe step save more =>
      obtain ⟨rfl,rfl⟩ := (close c _ rest).unique step
      refine ⟨_,_,rfl,rfl,rfl,?_,[],[],i,_,[],(r,s),(a,b),_,pending,.nil,rfl,
        rfl,rfl,rfl,?_,?_,?_⟩
      · change containsLT (pending ++ [10]) = true
        rw [TriviaAudit.append,show containsLT [10] = true from rfl,Bool.or_true]
      · rw [List.append_nil]; exact lex
      · rw [List.append_nil]; exact .emit ctx probe step save more
      · exact more


private theorem inside (ends : Ends c joined (10 :: 41 :: rest))
    (lex : Lexed c g args prev false pending gs (joined ++ (10 :: 41 :: rest)) src ms) :
    ∃ pre t post, src = pre ++ t :: post ∧ t.text.map Fin.val = [41] ∧
      rawTokens pre ++ t.leading = pending ++ (joined ++ [10]) ∧
      t.leading.getLast? = some 10 ∧ t.lineBefore = true ∧
      Resume c g args prev gs rest ms pre t post := by
  generalize size : joined.length = n
  induction n using Nat.strongRecOn generalizing joined prev pending gs src ms with
  | ind n ih =>
    by_cases empty : joined = []
    · subst joined
      obtain ⟨t,post,rfl,text,lead,flag,still⟩ := boundary lex
      exact ⟨[],t,post,rfl,text,lead,by rw [lead]; exact List.getLast?_concat,flag,still⟩
    generalize eq : joined ++ (10 :: 41 :: rest) = all at lex
    cases lex with
    | eof => simp at eq
    | discard _ step _ next =>
      subst all
      obtain ⟨after,rfl⟩ := ends [] joined rfl empty step
      have cut := List.append_cancel_right (step.parts.trans (List.append_assoc ..).symm)
      rw [cut] at ends size ⊢
      have small : after.length < n := by
        have pos := List.length_pos_iff.mpr step.nonempty
        rw [List.length_append] at size
        omega
      obtain ⟨pre,t,post,rfl,text,layout,lf,flag,still⟩ := ih _ small ends.drop next rfl
      exact ⟨pre,t,post,rfl,text,by simpa only [List.append_assoc] using layout,
        lf,flag,still.discard _⟩
    | emit _ _ step _ next =>
      subst all
      obtain ⟨after,rfl⟩ := ends [] joined rfl empty step
      have cut := List.append_cancel_right (step.parts.trans (List.append_assoc ..).symm)
      rw [cut] at ends size ⊢
      have small : after.length < n := by
        have pos := List.length_pos_iff.mpr step.nonempty
        rw [List.length_append] at size
        omega
      obtain ⟨pre,t,post,rfl,text,layout,lf,flag,still⟩ := ih _ small ends.drop next rfl
      refine ⟨_ :: pre,t,post,rfl,text,?_,lf,flag,still.emit _⟩
      simp only [List.nil_append] at layout
      simp only [rawTokens,List.flatMap_cons,List.append_assoc]
      simp only [rawTokens] at layout
      rw [layout]

/-- Locate the actual token emitted for the delimiter following the
joined parameters. This conclusion concerns the scanner alone and uses
no assumption about which right parenthesis the parser consumes. -/
theorem split (ends : Ends c joined (10 :: 41 :: rest))
    (lex : Lexed c g args prev false [] gs (joined ++ (10 :: 41 :: rest)) src ms) :
    ∃ pre t post, src = pre ++ t :: post ∧ t.text.map Fin.val = [41] ∧
      rawTokens pre ++ t.leading = joined ++ [10] ∧
      t.leading.getLast? = some 10 ∧ t.lineBefore = true ∧
      Resume c g args prev gs rest ms pre t post :=
  inside ends lex

end Ecma262.Runtime.DynamicEarlyAudit.Joined
