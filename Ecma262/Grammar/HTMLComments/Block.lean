module

public import Ecma262.Grammar.HTMLComments.Line

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.HTMLComments
open TriviaAudit FormatControls

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {c : Config} {g : Goal} {src chunk rest tail : Source} {p : CodePoint}
  {nt : NT} {a : Atom} {body : List Atom}

/-- The ordinary closing delimiter still determines the end of the
block itself. Only the optional HTML close comment can extend it. -/
def Block (src after : Source) (line : Bool) :=
  ∃ text, src = 47::42::(text ++ 42::47::after) ∧ Open text ∧ containsLT text = line

theorem Block.unique {a b : Bool} (one : Block src rest a) (two : Block src tail b) :
    rest = tail ∧ a = b := by
  obtain ⟨x,rfl,h,rfl⟩ := one
  obtain ⟨y,eq,k,rfl⟩ := two
  have parts := (List.cons.inj (List.cons.inj eq).2).2
  have same := first_close h k parts
  subst tail
  exact ⟨rfl,congrArg containsLT (List.append_cancel_right parts)⟩

private theorem open_break {left right : Source} (a : Open left) (b : Open right) (lt : Line p) :
    Open (left ++ p::right) := by
  intro xs ys eq
  have notSlash : p ≠ 47 := fun h => by subst p; exact (show ¬Line 47 by decide) lt
  have notStar : p ≠ 42 := fun h => by subst p; exact (show ¬Line 42 by decide) lt
  rcases List.append_eq_append_iff.mp eq with ⟨_|⟨q,ps⟩,rfl,e⟩|⟨_|⟨q,_|⟨r,rs⟩⟩,rfl,e⟩
  · exact notStar (List.cons.inj e).1
  · exact b ps ys (List.cons.inj e).2
  · exact notStar (List.cons.inj e).1.symm
  · exact notSlash (List.cons.inj (List.cons.inj e).2).1.symm
  · obtain ⟨rfl,more⟩ := List.cons.inj e
    obtain ⟨rfl,_⟩ := List.cons.inj more
    exact a xs rs rfl

theorem multi_block (web : Web c) (hit : lexical c .MultiLineComment src rest) :
    ∃ after, Block src after true ∧ (after = rest ∨ lexical c .HTMLCloseComment after rest) := by
  obtain ⟨a,p,b,after,rfl,left,_,lt,right,html⟩ := (web_multi web).mp hit
  refine ⟨after,⟨a ++ p::b,by simp,open_break left right lt,?_⟩,html⟩
  rw [contains]; exact ⟨_,by simp,lt⟩

theorem flat_block (web : Web c) (hit : lexical c .SingleLineDelimitedComment src rest) :
    Block src rest false := by
  obtain ⟨text,eq,h,k⟩ := (flat web).mp hit
  exact ⟨text,eq,k,h⟩

private theorem no_white_slash : ¬ White 47 := by
  rw [white_iff]; decide

theorem close_slashed (web : Web c) (hit : lexical c .HTMLCloseComment (47::42::src) rest) :
    ∃ after, Block (47::42::src) after false := by
  obtain ⟨pre,text,eq,⟨white,comments,rfl,ws,blocks⟩,clean⟩ := (closing web).mp hit
  cases white with
  | cons p ps =>
    obtain ⟨rfl,_⟩ := List.cons.inj eq
    exact False.elim (no_white_slash (ws _ (.head _)))
  | nil =>
    cases blocks with
    | nil => have bad := (List.cons.inj eq).1; contradiction
    | more clean good _ _ =>
      simp only [List.nil_append,List.cons_append,List.append_assoc] at eq
      exact ⟨_,_,eq,good,clean⟩

theorem slash_cases (web : Web c) (read : lexical c g.nt (47::42::src) rest) :
    (∃ after, Block (47::42::src) after true ∧ (after = rest ∨ lexical c .HTMLCloseComment after rest)) ∨
    Block (47::42::src) rest false ∨ lexical c .HTMLCloseComment (47::42::src) rest ∨
    rest = 42::src := by
  rcases slash (.inl rfl) read with h|h|h
  · rcases (comment web).mp h with multi|singleHit|html|close|flat
    · exact .inl (multi_block web multi)
    · obtain ⟨_,eq,_⟩ := single.mp singleHit
      have bad := (List.cons.inj (List.cons.inj eq).2).1
      contradiction
    · exact False.elim (ParseFailure.Closed.noLexical (slashClosed c) (by decide) html)
    · exact False.elim (ParseFailure.Closed.noLexical (slashClosed c) (by decide) close)
    · exact .inr (.inl (flat_block web flat))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- A multiline block cannot end immediately after its own closing
delimiter if the remaining source admits an HTMLCloseComment. This also
applies when the next character is ordinary whitespace. -/
theorem plain_block (web : Web c) (g : Goal)
    (bare : Block (chunk ++ rest) rest true)
    (hit : lexical c .MultiLineComment (chunk ++ rest) rest) :
    Longest c g (chunk ++ rest) chunk rest ↔ ∀ tail, ¬lexical c .HTMLCloseComment rest tail := by
  obtain ⟨text,eq,_,_⟩ := show Block (chunk ++ rest) rest true from bare
  constructor
  · intro best tail other
    obtain ⟨a,p,b,after,srcEq,left,clean,lt,right,_⟩ := (web_multi web).mp hit
    have same : rest = after :=
      (bare.unique (two := (show Block (chunk ++ rest) after true from
        ⟨a ++ p::b,by simp [srcEq],open_break left right lt,
          contains.mpr ⟨_,by simp,lt⟩⟩))).1
    subst after
    have longer : lexical c .MultiLineComment (chunk ++ rest) tail :=
      (web_multi web).mpr ⟨a,p,b,rest,srcEq,left,clean,lt,right,.inr other⟩
    have bound := best.maximal tail (goal_comment g ((comment web).mpr (.inl longer)))
    obtain ⟨_,_,e,_⟩ := (closing web).mp other
    simp [e] at bound
    omega
  · intro no
    refine ⟨rfl,?_,goal_comment g ((comment web).mpr (.inl hit)),?_,?_⟩
    · intro empty
      have len := congrArg List.length eq
      simp [empty] at len
      omega
    · intro tail read
      rw [eq] at read bare
      rcases slash_cases web read with ⟨endPos,b,h⟩|plain|close|rfl
      · obtain ⟨rfl,_⟩ := bare.unique b
        rcases h with rfl|alt
        · exact Nat.le_refl _
        · exact False.elim (no _ alt)
      · exact False.elim (Bool.noConfusion (bare.unique plain).2)
      · obtain ⟨_,plain⟩ := close_slashed web close
        exact False.elim (Bool.noConfusion (bare.unique plain).2)
      · simp; omega
    · rw [eq]
      exact fun h => False.elim (ParseFailure.Closed.noLexical (slashClosed c) (by decide) h)

theorem block_longest (web : Web c) (g : Goal) (stop : EndLine rest)
    (hit : lexical c .MultiLineComment (chunk ++ rest) rest) :
    Longest c g (chunk ++ rest) chunk rest := by
  obtain ⟨after,block,extra⟩ := multi_block web hit
  obtain ⟨text,eq,_,_⟩ := show Block (chunk ++ rest) after true from block
  have shorter : rest.length ≤ after.length := by
    rcases extra with rfl|html
    · exact Nat.le_refl _
    · obtain ⟨_,rfl⟩ := suffix (body := [.call .HTMLCloseComment []]) html
      simp
  refine ⟨rfl,?_,goal_comment g ((comment web).mpr (.inl hit)),?_,?_⟩
  · intro empty
    have len := congrArg List.length eq
    simp [empty] at len
    omega
  · intro tail read
    rw [eq] at read block
    rcases slash_cases web read with ⟨endPos,b,h⟩|plain|close|rfl
    · obtain ⟨rfl,_⟩ := block.unique b
      rcases h with rfl|alt
      · exact shorter
      rcases extra with rfl|html
      · cases after with
        | nil => simp
        | cons p more =>
          obtain ⟨pre,word,e,⟨ws,comments,rfl,spaces,bs⟩,_⟩ := (closing web).mp alt
          cases ws with
          | cons => exact False.elim (white_not_line (spaces _ (.head _)) ((List.cons.inj e).1 ▸ stop))
          | nil =>
            cases bs <;> obtain ⟨rfl,_⟩ := List.cons.inj e
            all_goals exact False.elim (by change Line _ at stop; revert stop; decide)
      · exact close_limit web stop html alt
    · exact False.elim (Bool.noConfusion (block.unique plain).2)
    · obtain ⟨_,plain⟩ := close_slashed web close
      exact False.elim (Bool.noConfusion (block.unique plain).2)
    · simp; omega
  · rw [eq]
    exact fun h => False.elim (ParseFailure.Closed.noLexical (slashClosed c) (by decide) h)

end Ecma262.Grammar.HTMLComments
