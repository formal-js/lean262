module

public import Ecma262.Grammar.HTMLComments.Base

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.HTMLComments
open TriviaAudit FormatControls

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {c : Config} {g : Goal} {src chunk rest tail : Source} {p : CodePoint}
  {nt : NT} {a : Atom} {body : List Atom}

/-- An optional sequence of single-line delimited comments. Each
closing marker may be followed by an arbitrary span of whitespace. -/
inductive Blocks : Source → Prop where
  | nil : Blocks []
  | more {text white later : Source}
      (clean : containsLT text = false) (openText : Open text)
      (spaces : ∀ p ∈ white, White p) (next : Blocks later) :
      Blocks (47::42::(text ++ 42::47::(white ++ later)))

theorem blanks (h : ∀ p ∈ chunk, White p) : containsLT chunk = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨q,m,l⟩ := contains.mp yes
  exact white_not_line (h q m) l

theorem Blocks.clean (h : Blocks chunk) : containsLT chunk = false := by
  induction h with
  | nil => rfl
  | @more text white later clean _ ws _ ih =>
    change containsLT ([47,42] ++ (text ++ ([42,47] ++ (white ++ later)))) = false
    rw [TriviaAudit.append,TriviaAudit.append,TriviaAudit.append,TriviaAudit.append,clean,blanks ws,ih]
    rfl

private theorem block_step (web : Web c) :
    Reads c [.opt (.call .SingleLineDelimitedCommentSequence [])] src rest ↔
      src = rest ∨ ∃ text white later, src = 47::42::(text ++ 42::47::(white ++ later)) ∧
        containsLT text = false ∧ Open text ∧ (∀ p ∈ white, White p) ∧
        Reads c [.opt (.call .SingleLineDelimitedCommentSequence [])] later rest := by
  have grammar : productions c .SingleLineDelimitedCommentSequence =
      rulesSingleLineDelimitedCommentSequence := by
    change (if c.annexB && !c.moduleGoal then _ else _) = _
    exact ite_eq_left web
  unfold rulesSingleLineDelimitedCommentSequence at grammar
  rw [optional]
  apply or_congr Iff.rfl
  change lexical c .SingleLineDelimitedCommentSequence _ _ ↔ _
  rw [singleton grammar,seq]
  constructor
  · rintro ⟨mid,read,later⟩
    obtain ⟨text,eq,clean,good⟩ := (flat web).mp read
    obtain ⟨more,before,h⟩ := (seq _).mp later
    obtain ⟨white,eq',ws⟩ := (spaces web).mp before
    exact ⟨text,white,more,by rw [eq,eq'],clean,good,ws,h⟩
  · rintro ⟨text,white,more,rfl,clean,good,ws,h⟩
    exact ⟨_,(flat web).mpr ⟨text,rfl,clean,good⟩,
      (seq _).mpr ⟨more,(spaces web).mpr ⟨white,rfl,ws⟩,h⟩⟩

private theorem blocks_of_read {src : Source} (web : Web c)
    (read : Reads c [.opt (.call .SingleLineDelimitedCommentSequence [])] src rest) :
    ∃ text, src = text ++ rest ∧ Blocks text := by
  rcases (block_step web).mp read with eq|⟨text,white,later,rfl,clean,good,ws,h⟩
  · exact ⟨[],eq,.nil⟩
  · obtain ⟨more,rfl,b⟩ := blocks_of_read web h
    exact ⟨_,by simp,.more clean good ws b⟩
termination_by src.length
decreasing_by subst src; simp; omega

theorem blocks (web : Web c) :
    Reads c [.opt (.call .SingleLineDelimitedCommentSequence [])] src rest ↔
      ∃ text, src = text ++ rest ∧ Blocks text := by
  refine ⟨blocks_of_read web,?_⟩
  rintro ⟨text,rfl,b⟩
  induction b with
  | nil => exact (block_step web).mpr (.inl rfl)
  | more clean good ws _ ih =>
    exact (block_step web).mpr (.inr ⟨_,_,_,by simp,clean,good,ws,ih⟩)

def Padding (prefixText : Source) :=
  ∃ white comments, prefixText = white ++ comments ∧
    (∀ p ∈ white, White p) ∧ Blocks comments

theorem Padding.clean (h : Padding chunk) : containsLT chunk = false := by
  obtain ⟨_,_,rfl,ws,b⟩ := h
  rw [TriviaAudit.append,blanks ws,b.clean];rfl

/-- HTMLCloseComment by itself excludes all four line terminators,
including inside the optional comments that precede its marker. -/
theorem closing (web : Web c) :
    lexical c .HTMLCloseComment src rest ↔
      ∃ pre text, src = pre ++ 45::45::62::(text ++ rest) ∧ Padding pre ∧
        containsLT text = false := by
  have grammar : productions c .HTMLCloseComment = rulesHTMLCloseComment := by
    change (if c.annexB && !c.moduleGoal then _ else _) = _
    exact ite_eq_left web
  unfold rulesHTMLCloseComment at grammar
  rw [singleton grammar,seq]
  constructor
  · rintro ⟨mid,first,later⟩
    obtain ⟨white,rfl,ws⟩ := (spaces web).mp first
    obtain ⟨tail,b,more⟩ := (seq _).mp later
    obtain ⟨comments,rfl,good⟩ := (blocks web).mp b
    obtain ⟨last,mark,after⟩ := (seq _).mp more
    obtain ⟨text,rfl,clean⟩ := single_text.mp after
    exact ⟨white ++ comments,text,by rw [(fixed [45,45,62]).mp mark,List.append_assoc];rfl,
      ⟨white,comments,rfl,ws,good⟩,clean⟩
  · rintro ⟨pre,text,rfl,⟨white,comments,rfl,ws,b⟩,clean⟩
    rw [List.append_assoc]
    exact ⟨_,(spaces web).mpr ⟨white,rfl,ws⟩,(seq _).mpr ⟨_,(blocks web).mpr ⟨comments,rfl,b⟩,
      (seq _).mpr ⟨_,(fixed [45,45,62]).mpr rfl,single_text.mpr ⟨text,rfl,clean⟩⟩⟩⟩

theorem closing_clean (web : Web c) (read : lexical c .HTMLCloseComment (chunk ++ rest) rest) :
    containsLT chunk = false := by
  obtain ⟨pre,text,eq,h,clean⟩ := (closing web).mp read
  have same : chunk = pre ++ ([45,45,62] ++ text) :=
    List.append_cancel_right (bs := rest) (by simpa using eq)
  rw [same,TriviaAudit.append,h.clean,TriviaAudit.append,clean];rfl

theorem line_close (web : Web c) :
    lexical c .SingleLineHTMLCloseComment src rest ↔
      ∃ mid, lexical c .LineTerminatorSequence src mid ∧ lexical c .HTMLCloseComment mid rest := by
  have grammar : productions c .SingleLineHTMLCloseComment = rulesSingleLineHTMLCloseComment := by
    change (if c.annexB && !c.moduleGoal then _ else _) = _
    exact ite_eq_left web
  unfold rulesSingleLineHTMLCloseComment at grammar
  rw [singleton grammar,seq];rfl

end Ecma262.Grammar.HTMLComments
