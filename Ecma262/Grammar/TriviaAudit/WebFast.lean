module

public import Ecma262.Grammar.TriviaAudit.WebFast.Closing

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TriviaAudit
open HTMLComments Chart

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace WebFast

variable {c : Config} {g : Goal} {src chunk rest : Source}

private theorem later (late : g ≠ .initial) (read : lexical c g.nt (47::42::src) rest) :
    lexical c .Comment (47::42::src) rest ∨ rest = 42::src := by
  let choices := [NT.WhiteSpace,.LineTerminator,.Comment,.CommonToken,
    .RightBracePunctuator,.TemplateSubstitutionTail,.RegularExpressionLiteral,.DivPunctuator]
  have rows : (productions c g.nt).all (branch choices) = true := by
    cases g <;> first | rfl | contradiction
  obtain ⟨j,m,h⟩ := choose rows read
  simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals try exact False.elim (ParseFailure.Closed.noLexical (slashClosed c) (by decide) h)
  · exact .inl h
  · exact False.elim (LexicalDeterminism.no_regexp (.inl rfl) h)
  · apply Or.inr
    rcases (alternatives (body := [.chars [47]]) (other := [.chars [47,61]]) rfl).mp h with div|eq
    · exact (List.cons.inj ((fixed [47]).mp div)).2.symm
    · exact False.elim ((show (42 : CodePoint) ≠ 61 by decide)
        (List.cons.inj (List.cons.inj ((fixed [47,61]).mp eq)).2).1)

private theorem flat_best (web : Web c) (good : Open chunk) (clean : containsLT chunk = false)
    (stop : g = .initial → ∀ tail, ¬lexical c .HTMLCloseComment rest tail) :
    Longest c g (47::42::(chunk ++ 42::47::rest)) (47::42::(chunk ++ [42,47])) rest := by
  have hit := (flat (src := 47::42::(chunk ++ 42::47::rest)) (rest := rest) web).mpr
    ⟨chunk,rfl,clean,good⟩
  have b := flat_block web hit
  refine ⟨by simp,by simp,goal_comment g ((HTMLComments.comment web).mpr
    (.inr (.inr (.inr (.inr hit))))),?_,
    fun h => False.elim (ParseFailure.Closed.noLexical (slashClosed c) (by decide) h)⟩
  intro tail read
  by_cases early : g = .initial
  · rcases slash_cases web read with ⟨_,other,_⟩|other|html|rfl
    · exact False.elim (Bool.false_ne_true (b.unique other).2)
    · rw [(b.unique other).1]; exact Nat.le_refl _
    · exact False.elim (stop early _ ((flat_prefix web _ clean good).mp html))
    · simp;omega
  · rcases later early read with sub|rfl
    · rcases (HTMLComments.comment web).mp sub with multi|one|markup|close|single
      · obtain ⟨_,other,_⟩ := multi_block web multi
        exact False.elim (Bool.false_ne_true (b.unique other).2)
      · obtain ⟨_,eq,_⟩ := TriviaAudit.single.mp one
        exact False.elim ((show (42 : CodePoint) ≠ 47 by decide)
          (List.cons.inj (List.cons.inj eq).2).1)
      · exact False.elim (ParseFailure.Closed.noLexical (slashClosed c) (by decide) markup)
      · exact False.elim (ParseFailure.Closed.noLexical (slashClosed c) (by decide) close)
      · rw [(b.unique (flat_block web single)).1]; exact Nat.le_refl _
    · simp;omega

private theorem multi_read (web : Web c) (good : Open chunk) (lt : containsLT chunk = true)
    (extra : src = rest ∨ lexical c .HTMLCloseComment src rest) :
    lexical c .MultiLineComment (47::42::(chunk ++ 42::47::src)) rest := by
  have eq := List.takeWhile_append_dropWhile (p := linePart) (l := chunk)
  obtain ⟨clean,stop⟩ := linePart_spec chunk
  cases e : chunk.dropWhile linePart with
  | nil =>
    rw [e,List.append_nil] at eq
    rw [eq,lt] at clean; contradiction
  | cons p ps =>
    rw [e] at eq stop
    have good' : Open (chunk.takeWhile linePart ++ p::ps) := eq.symm ▸ good
    refine (web_multi web).mpr ⟨_,p,ps,src,?_,?_,clean,stop,?_,extra⟩
    · simpa using congrArg (fun t => (47::42::(t ++ 42::47::src) : Source)) eq.symm
    · intro x y h
      exact good' x (y ++ p::ps) (by rw [h];simp)
    · intro x y h
      exact good' (chunk.takeWhile linePart ++ p::x) y (by rw [h];simp)

private def bareFlat (web : Web c) (g : Goal) (text after : Source)
    (good : Open text) (clean : containsLT text = false)
    (stop : g = .initial → ∀ tail, ¬lexical c .HTMLCloseComment after tail) :
    Lexeme c g (47::42::(text ++ 42::47::after)) :=
  .found (47::42::(text ++ [42,47])) after (flat_best web good clean stop)
    (.isTrue (.inr (.inr (.inl ((HTMLComments.comment web).mpr
      (.inr (.inr (.inr (.inr ((flat web).mpr ⟨text,rfl,clean,good⟩))))))))))

private def finishFlat (web : Web c) (text after : Source)
    (good : Open text) (clean : containsLT text = false) :
    Lexeme c .initial (47::42::(text ++ 42::47::after)) :=
  match extension web after with
  | .absent no => bareFlat web .initial text after good clean (fun _ => no)
  | .found left right eq read stop =>
    have hit := (flat_prefix web text clean good).mpr read
    .found (47::42::(text ++ 42::47::left)) right (by
      have split : 47::42::(text ++ 42::47::after) = (47::42::(text ++ 42::47::left)) ++ right :=
        by simp [eq]
      rw [split] at hit ⊢
      exact initial_longest web hit stop)
      (.isTrue (.inr (.inr (.inr (.inr hit)))))

private def finishMulti (web : Web c) (g : Goal) (text after : Source)
    (good : Open text) (lt : containsLT text = true) :
    Lexeme c g (47::42::(text ++ 42::47::after)) :=
  match extension web after with
  | .absent no =>
    have hit := multi_read (src := after) (rest := after) web good lt (.inl rfl)
    .found (47::42::(text ++ [42,47])) after (by
      have split : 47::42::(text ++ 42::47::after) = (47::42::(text ++ [42,47])) ++ after :=
        by simp
      have b : Block (47::42::(text ++ 42::47::after)) after true := ⟨_,rfl,good,lt⟩
      rw [split] at hit b ⊢
      exact (plain_block web g b hit).mpr no)
      (.isTrue (.inr (.inr (.inl ((HTMLComments.comment web).mpr (.inl hit))))))
  | .found left right eq read stop =>
    have hit := multi_read web good lt (.inr read)
    .found (47::42::(text ++ 42::47::left)) right (by
      have split : 47::42::(text ++ 42::47::after) = (47::42::(text ++ 42::47::left)) ++ right :=
        by simp [eq]
      rw [split] at hit ⊢
      exact block_longest web g stop hit)
      (.isTrue (.inr (.inr (.inl ((HTMLComments.comment web).mpr (.inl hit))))))

/-- A line-free block can absorb an HTML close marker only as padding to
the extra *initial* alternative. The multiline rule absorbs one in every
lexical goal. Both decisions are justified against all competing rules. -/
def block (web : Web c) (g : Goal) (text after : Source) (good : Open text) :
    Lexeme c g (47::42::(text ++ 42::47::after)) :=
  if lt : containsLT text then finishMulti web g text after good lt
  else if early : g = .initial then
    by rw [early];exact finishFlat web text after good (Bool.eq_false_iff.mpr lt)
  else bareFlat web g text after good (Bool.eq_false_iff.mpr lt)
    (fun eq => False.elim (early eq))

end WebFast

/-- The Annex B delimited comment scanner. Only closed blocks in web
script mode use the shortcut. All other cases request ordinary lookup. -/
def webFast (c : Config) (g : Goal) : (src : Source) → Option (Lexeme c g src)
  | p :: q :: src =>
    if h : p = 47 ∧ q = 42 ∧ (c.annexB && !c.moduleGoal) = true then
      match found : closeAt 0 src with
      | none => none
      | some n => some (by
          rw [h.1,h.2.1]
          exact (closeAt_split found).1.symm ▸
            WebFast.block h.2.2 g (src.take n) (src.drop (n+2)) (closeAt_split found).2)
    else none
  | _ => none

/-- Exact domain of the fast path, independent of which lookahead the
syntactic context permits. The lookahead can change the endpoint. -/
theorem webFast_iff {c : Config} {g : Goal} {src : Source} :
    (webFast c g src).isSome = true ↔
    Web c ∧ ∃ text after : Source, src = 47::42::(text ++ 42::47::after) ∧ Open text := by
  constructor
  · intro hit
    rcases src with _|⟨p,_|⟨q,src⟩⟩ <;> try contradiction
    rw [webFast] at hit
    split at hit
    · rename_i yes
      obtain ⟨rfl,rfl,web⟩ := yes
      split at hit
      · contradiction
      rename_i n found
      obtain ⟨eq,good⟩ := closeAt_split found
      exact ⟨web,_,_,congrArg (fun s => (47::42::s : Source)) eq,good⟩
    · contradiction
  · rintro ⟨web,text,after,rfl,good⟩
    rw [webFast,dite_eq_left ⟨rfl,rfl,web⟩]
    split
    · rename_i none
      rw [WebFast.closeAt_open good] at none
      contradiction
    · rfl

namespace WebFast

private def skipped {c : Config} {g : Goal} {src : Source} : Lexeme c g src → Prop
  | .found _ _ _ (.isTrue _) => True
  | _ => False

private theorem block_skips {c : Config} (web : Web c) (g : Goal)
    (text after : Source) (good : Open text) :
    skipped (block web g text after good) := by
  rw [block]
  split
  · rw [finishMulti]
    split <;> trivial
  · split
    · rename_i early
      subst g
      change skipped (finishFlat _ _ _ _ _)
      rw [finishFlat]
      split <;> trivial
    · trivial

private theorem cast_skips {c : Config} {g : Goal} {src text after : Source}
    (web : Web c) (eq : text ++ 42::47::after = src) (good : Open text) :
    skipped (src := 47::42::src) (g := g) (c := c)
      (eq ▸ block web g text after good) := by
  subst src
  exact block_skips web g text after good

/-- A hit is always a discard, never an empty lexeme or a token. -/
theorem discard {c : Config} {g : Goal} {src : Source} {x : Lexeme c g src}
    (yes : webFast c g src = some x) :
    ∃ chunk rest step hit, x = .found chunk rest step (.isTrue hit) := by
  have skip : skipped x := by
    rcases src with _|⟨p,_|⟨q,src⟩⟩ <;> try contradiction
    rw [webFast] at yes
    split at yes
    · rename_i pre
      obtain ⟨rfl,rfl,web⟩ := pre
      split at yes
      · contradiction
      rename_i n found
      cases yes
      exact cast_skips web (closeAt_split found).1.symm (closeAt_split found).2
    · contradiction
  cases x with
  | none => contradiction
  | found chunk rest step dec =>
    cases dec with
    | isFalse => contradiction
    | isTrue found => exact ⟨_,_,_,found,rfl⟩

end WebFast
end Ecma262.Grammar.TriviaAudit
