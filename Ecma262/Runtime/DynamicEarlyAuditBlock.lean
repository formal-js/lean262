module

public import Ecma262.Runtime.DynamicEarlyAuditShorten
public import Ecma262.Grammar.HTMLComments.Block

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.LexBoundary
open Grammar TriviaAudit HTMLComments

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {c : Config} {g : Goal} {xs chunk rest tail after : Source}

/-- In the ordinary grammar there is a single block form. Annex B
distinguishes blocks with and without a line terminator. In either
case the first closing marker determines the extent of the block
itself, before an optional HTMLCloseComment. -/
private theorem classify (hit : lexical c .Comment (47 :: 42 :: xs) rest) :
    ∃ mid line, Block (47 :: 42 :: xs) mid line ∧
      (mid = rest ∨ lexical c .HTMLCloseComment mid rest) := by
  have notSingle (one : lexical c .SingleLineComment (47 :: 42 :: xs) rest) : False := by
    obtain ⟨_,eq,_⟩ := single.mp one
    have bad := (List.cons.inj (List.cons.inj eq).2).1
    contradiction
  by_cases web : Web c
  · rcases (HTMLComments.comment web).mp hit with multiHit|one|opening|closing|flat
    · obtain ⟨mid,block,last⟩ := multi_block web multiHit
      exact ⟨mid,true,block,last⟩
    · exact (notSingle one).elim
    · exact (ParseFailure.Closed.noLexical (slashClosed c) (by decide) opening).elim
    · exact (ParseFailure.Closed.noLexical (slashClosed c) (by decide) closing).elim
    · exact ⟨_,false,flat_block web flat,.inl rfl⟩
  · have grammar : productions c .Comment = rulesComment := by
      change (if c.annexB && !c.moduleGoal then _ else _) = _
      exact ite_eq_right web
    unfold rulesComment at grammar
    rcases (alternatives grammar).mp hit with many|one
    · obtain ⟨text,eq,ok⟩ := (multi web).mp many
      exact ⟨_,_,⟨text,eq,ok,rfl⟩,.inl rfl⟩
    · exact (notSingle one).elim

private theorem closed (skip : trivia c (47 :: 42 :: xs) rest) :
    ∃ mid line, Block (47 :: 42 :: xs) mid line := by
  rcases skip with white|lt|commentHit|hash|html
  · exact (ParseFailure.Closed.noLexical (slashClosed c) (by decide) white).elim
  · exact (ParseFailure.Closed.noLexical (slashClosed c) (by decide) lt).elim
  · obtain ⟨mid,line,block,_⟩ := classify commentHit
    exact ⟨mid,line,block⟩
  · exact (ParseFailure.Closed.noLexical (slashClosed c) (by decide) hash).elim
  · by_cases web : Web c
    · obtain ⟨mid,block⟩ := close_slashed web html
      exact ⟨mid,false,block⟩
    · exact (disabled web (by decide) html).elim

private theorem html_suffix (h : lexical c .HTMLCloseComment (xs ++ 10 :: tail) after) :
    ∃ suffix, after = suffix ++ 10 :: tail := by
  by_cases web : Web c
  · obtain ⟨pre,eq⟩ := suffix (body := [.call .HTMLCloseComment []]) h
    have clean := closing_clean (chunk := pre) (rest := after) web (eq ▸ h)
    rcases List.append_eq_append_iff.mp eq with ⟨more,grew,parts⟩|⟨more,_,same⟩
    · cases more with
      | nil => exact ⟨[],parts.symm⟩
      | cons x more =>
        obtain ⟨rfl,_⟩ := List.cons.inj parts
        rw [grew,TriviaAudit.append,TriviaAudit.cons (p := 10),show containsLT [10] = true by rfl,
          Bool.true_or,Bool.or_true] at clean
        contradiction
    · exact ⟨more,same⟩
  · exact (disabled web (by decide) h).elim

private theorem extend {line : Bool} (h : Block xs rest line) (more : Source) :
    Block (xs ++ more) (rest ++ more) line := by
  obtain ⟨text,rfl,ok,flag⟩ := h
  exact ⟨text,by simp,ok,flag⟩

/-- For any lexical goal on the extended text, the matched input
element cannot consume the appended LF. This also covers a web
HTMLCloseComment whose optional padding begins with a block comment. -/
theorem block_suffix (skip : trivia c (47 :: 42 :: xs) rest)
    (read : lexical c g.nt ((47 :: 42 :: xs) ++ 10 :: tail) after) :
    ∃ suffix, after = suffix ++ 10 :: tail := by
  obtain ⟨mid,line,block⟩ := closed skip
  rcases slash (g := g) (src := xs ++ 10 :: tail) (.inl rfl) read with hit|html|div
  · obtain ⟨stop,_,another,extra⟩ := classify hit
    obtain rfl := ((extend block (10 :: tail)).unique another).1
    rcases extra with same|continuation
    · exact ⟨mid,same.symm⟩
    · exact html_suffix continuation
  · exact html_suffix (xs := 47 :: 42 :: xs) html
  · exact ⟨42 :: xs,div⟩

/-- Maximality against every alternative extent of the extended source,
with no restriction on the code points after the LF. -/
theorem block_bound (step : Longest c g (47 :: 42 :: xs) chunk rest)
    (skip : trivia c (47 :: 42 :: xs) rest)
    (read : lexical c g.nt ((47 :: 42 :: xs) ++ 10 :: tail) after) :
    rest.length + (10 :: tail).length ≤ after.length := by
  obtain ⟨suffix,rfl⟩ := block_suffix (g := g) skip read
  rw [List.length_append]
  exact Nat.add_le_add_right (step.maximal suffix ((goal g (safe_lf tail)).mp read)) _


/-- Even a speculative read under another goal stays in the fragment. -/
theorem contained_block (skip : trivia c (47 :: 42 :: xs) rest) (tail : Source) :
    Contained c (47 :: 42 :: xs) (10 :: tail) := by
  intro g chunk after step
  exact block_suffix (g := g) skip step.recognized

theorem block_extend (step : Longest c g (47 :: 42 :: xs) chunk rest)
    (skip : trivia c (47 :: 42 :: xs) rest) (tail : Source) :
    Longest c g ((47 :: 42 :: xs) ++ 10 :: tail) chunk (rest ++ 10 :: tail) ∧
    trivia c ((47 :: 42 :: xs) ++ 10 :: tail) (rest ++ 10 :: tail) := by
  refine ⟨⟨?_,step.nonempty,(goal g (safe_lf tail)).mpr step.recognized,?_,?_⟩,
    (trivia_iff (safe_lf tail)).mpr skip⟩
  · rw [step.parts,List.append_assoc]
  · intro after read
    rw [List.length_append]
    exact block_bound step skip read
  · intro number
    exact (ParseFailure.Closed.noLexical (slashClosed c) (by decide) number).elim

end Ecma262.Runtime.DynamicEarlyAudit.LexBoundary
