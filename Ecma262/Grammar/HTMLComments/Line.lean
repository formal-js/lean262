module

public import Ecma262.Grammar.HTMLComments.Marks

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.HTMLComments
open TriviaAudit FormatControls

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {c : Config} {g : Goal} {src chunk rest tail : Source} {p : CodePoint}
  {nt : NT} {a : Atom} {body : List Atom}

theorem sequence_unique (a : lexical c .LineTerminatorSequence src rest)
    (b : lexical c .LineTerminatorSequence src tail) : rest = tail := by
  rcases TriviaAudit.sequence.mp a with ⟨p,rfl,_,h⟩|rfl <;>
    rcases TriviaAudit.sequence.mp b with ⟨q,eq,_,k⟩|eq
  · exact (List.cons.inj eq).2
  · obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    exact False.elim (h rfl rfl)
  · obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    exact False.elim (k rfl rfl)
  · exact (List.cons.inj (List.cons.inj eq).2).2

theorem close_limit (web : Web c) (stop : EndLine rest)
    (read : lexical c .HTMLCloseComment src rest)
    (other : lexical c .HTMLCloseComment src tail) : rest.length ≤ tail.length := by
  obtain ⟨chunk,eq⟩ := suffix (body := [.call .HTMLCloseComment []]) read
  obtain ⟨extra,eq'⟩ := suffix (body := [.call .HTMLCloseComment []]) other
  exact length_bound (closing_clean web (chunk := chunk) (rest := rest) (eq ▸ read)) stop
    (eq.symm.trans eq') (closing_clean web (chunk := extra) (rest := tail) (eq' ▸ other))

private def nonLine := [NT.WhiteSpace,.HashbangComment,.HTMLCloseComment,.MultiLineComment,
  .SingleLineComment,.SingleLineHTMLOpenComment,.SingleLineDelimitedComment,
  .SingleLineDelimitedCommentSequence,.WhiteSpaceSequence]

private theorem closed (c : Config) (h : Line p) : ParseFailure.Closed c nonLine p := by
  rcases c with ⟨a,b,_⟩
  have web : ([10,13,8232,8233] : Source).all (ParseFailure.Closed {annexB := true} nonLine) := by
    decide +kernel
  have off : ([10,13,8232,8233] : Source).all (ParseFailure.Closed {} nonLine) := by
    decide +kernel
  cases a <;> cases b
  all_goals first | exact List.all_eq_true.mp web _ h | exact List.all_eq_true.mp off _ h

private theorem line_or_html (web : Web c) (h : Line p)
    (read : lexical c g.nt (p::src) rest) :
    rest = src ∨ lexical c .SingleLineHTMLCloseComment (p::src) rest := by
  have no := closed c h
  rcases line_trivia h read with white|lt|commentHit|hash|close
  · exact False.elim (ParseFailure.Closed.noLexical no (by decide) white)
  · obtain ⟨_,eq,_⟩ := line.mp lt
    exact .inl (List.cons.inj eq).2.symm
  · rcases (comment web).mp commentHit with hit|hit|hit|hit|hit
    all_goals first
      | exact .inr hit
      | exact False.elim (ParseFailure.Closed.noLexical no (by decide) hit)
  · exact False.elim (ParseFailure.Closed.noLexical no (by decide) hash)
  · exact False.elim (ParseFailure.Closed.noLexical no (by decide) close)

/-- In the extended grammar a line code point is maximal by itself
exactly when it does not start the extended close-comment production.
This checks the CRLF lookahead in the latter production. -/
theorem plain_line (web : Web c) (g : Goal) (h : Line p) :
    Longest c g (p::src) [p] src ↔
    ∀ tail, ¬lexical c .SingleLineHTMLCloseComment (p::src) tail := by
  constructor
  · intro best tail other
    have bound := best.maximal tail (goal_comment g
      ((comment web).mpr (.inr (.inr (.inr (.inl other))))))
    obtain ⟨mid,seq,close⟩ := (line_close web).mp other
    obtain ⟨pre,text,e,_⟩ := (closing web).mp close
    rcases TriviaAudit.sequence.mp seq with ⟨q,eq,_⟩|eq
    all_goals
      have len := congrArg List.length eq
      simp [e] at len
      omega
  · intro no
    refine ⟨rfl,by simp,?_,?_,fun x =>
      False.elim (ParseFailure.Closed.noLexical (lineClosed c h) (by decide) x)⟩
    · have member : ⟨[],[.call .LineTerminator []],.always⟩ ∈ productions c g.nt := by
        cases g <;> try exact .tail _ (.head _)
        change _ ∈ (if c.annexB && !c.moduleGoal then rulesInputElementHashbangOrRegExp_B
          else rulesInputElementHashbangOrRegExp)
        split <;> exact .tail _ (.head _)
      exact Notation.alternative_iff.mpr ⟨_,input [p],member,rfl,rfl,line.mpr ⟨_,rfl,h⟩,rfl⟩
    · intro tail alt
      rcases line_or_html web h alt with rfl|close
      · exact Nat.le_refl _
      · exact False.elim (no _ close)

private theorem begin_line (web : Web c) (read : lexical c .SingleLineHTMLCloseComment src rest) :
    ∃ p more, src = p::more ∧ Line p ∧ rest.length ≤ more.length := by
  obtain ⟨mid,seq,close⟩ := (line_close web).mp read
  obtain ⟨chunk,rfl⟩ := suffix (body := [.call .HTMLCloseComment []]) close
  rcases TriviaAudit.sequence.mp seq with ⟨p,rfl,h,_⟩|rfl
  · exact ⟨_,_,rfl,h,by simp⟩
  · exact ⟨_,_,rfl,by decide,by simp; omega⟩

/-- A complete line followed by a closing comment beats the ordinary
single-code-point terminator at every lexical goal. -/
theorem line_longest (web : Web c) (g : Goal)
    (hit : lexical c .SingleLineHTMLCloseComment (chunk ++ rest) rest)
    (stop : EndLine rest) : Longest c g (chunk ++ rest) chunk rest := by
  obtain ⟨p,more,eq,h,bound⟩ := begin_line web hit
  refine ⟨rfl,?_,goal_comment g ((comment web).mpr (.inr (.inr (.inr (.inl hit))))),?_,?_⟩
  · intro empty
    rw [empty,List.nil_append] at eq
    rw [eq,List.length_cons] at bound
    omega
  · intro tail read
    rw [eq] at read
    rcases line_or_html web h read with rfl|other
    · exact bound
    · rw [← eq] at other
      obtain ⟨a,x,d⟩ := (line_close web).mp hit
      obtain ⟨b,y,e⟩ := (line_close web).mp other
      cases sequence_unique x y
      exact close_limit web stop d e
  · rw [eq]
    exact fun h' => False.elim (ParseFailure.Closed.noLexical (lineClosed c h) (by decide) h')

theorem as_line (web : Web c)
    (hit : lexical c .SingleLineHTMLCloseComment (chunk ++ rest) rest) :
    containsLT chunk = true := by
  obtain ⟨p,more,eq,h,bound⟩ := begin_line web hit
  rw [contains]
  cases chunk with
  | nil =>
    rw [List.nil_append] at eq
    rw [eq,List.length_cons] at bound
    omega
  | cons => exact ⟨p,List.mem_cons.mpr (.inl (List.cons.inj eq).1.symm),h⟩

end Ecma262.Grammar.HTMLComments
