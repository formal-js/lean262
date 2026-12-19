module

public import Ecma262.Grammar.TriviaAudit.Spacing
public import Ecma262.Grammar.TriviaAudit.WebFast
public import Ecma262.Grammar.TriviaAudit.WebSpace

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TriviaAudit
open Chart FormatControls HTMLComments

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- A chart-free lookup restricted to discarded input elements. -/
def fastTrivia (c : Config) (g : Goal) (src : Source) : Option (Lexeme c g src) :=
  spaceFast c g src <|> commentFast c g src <|> webFast c g src <|> webSpace c g src

variable {c : Config} {g : Goal} {src chunk rest : Source} {p : CodePoint}

namespace Coverage

private theorem available {x y : Option α} :
    (x <|> y).isSome = true ↔ x.isSome = true ∨ y.isSome = true := by
  cases x <;> simp

private theorem choices :
    (fastTrivia c g src).isSome = true ↔
      (spaceFast c g src).isSome = true ∨ (commentFast c g src).isSome = true ∨
      (webFast c g src).isSome = true ∨ (webSpace c g src).isSome = true := by
  simp only [fastTrivia,available]

private theorem space (h : Line p ∨ White p) :
    (fastTrivia c g (p::src)).isSome = true := by
  apply choices.mpr
  by_cases web : Web c
  · exact .inr (.inr (.inr (webSpace_iff.mpr
      ⟨web,h.imp_right (fun w => .inl w)⟩)))
  · apply Or.inl
    rw [spaceFast]
    erw [dite_eq_left web]
    split
    · rfl
    rename_i no
    have w := h.resolve_left no
    rw [White,space_agreement] at w
    rw [dite_eq_left w]
    rfl

private theorem block (ok : Open chunk) :
    (fastTrivia c g (47::42::(chunk ++ 42::47::rest))).isSome = true := by
  apply choices.mpr
  by_cases web : Web c
  · exact .inr (.inr (.inl (webFast_iff.mpr ⟨web,_,_,rfl,ok⟩)))
  · apply Or.inr; apply Or.inl
    rw [commentFast,dite_eq_right (by decide),dite_eq_right (by
      intro h; exact (show (47 : CodePoint) ≠ 35 by decide) h.1),
      dite_eq_left ⟨rfl,rfl,web⟩]
    split
    · rename_i h
      rw [WebFast.closeAt_open ok] at h
      contradiction
    · rfl

private theorem twoSlashes (read : lexical c .SingleLineComment src rest) :
    (fastTrivia c g src).isSome = true := by
  obtain ⟨_,rfl,_⟩ := single.mp read
  exact choices.mpr (.inr (.inl rfl))

private theorem comments (hit : lexical c .Comment src rest) :
    (fastTrivia c g src).isSome = true := by
  by_cases web : Web c
  · rcases (HTMLComments.comment web).mp hit with multi|one|beginMark|lineMark|flat
    · obtain ⟨_,⟨_,rfl,ok,_⟩,_⟩ := multi_block web multi
      exact block ok
    · exact twoSlashes one
    · obtain ⟨_,rfl,_⟩ := (opening web).mp beginMark
      exact choices.mpr (.inr (.inr (.inr (webSpace_iff.mpr
        ⟨web,.inr (.inr (.inl ⟨rfl,rfl⟩))⟩))))
    · obtain ⟨_,seq,_⟩ := (line_close web).mp lineMark
      rcases sequence.mp seq with ⟨_,rfl,lt,_⟩|rfl
      · exact space (.inl lt)
      · exact space (.inl (by decide))
    · obtain ⟨_,rfl,ok,_⟩ := flat_block web flat
      exact block ok
  · have grammar : productions c .Comment = rulesComment := by
      change (if c.annexB && !c.moduleGoal then _ else _) = _
      exact ite_eq_right web
    unfold rulesComment at grammar
    rcases (alternatives grammar).mp hit with multiHit|one
    · obtain ⟨_,rfl,ok⟩ := (multi web).mp multiHit
      exact block ok
    · exact twoSlashes one

private theorem html {g' : Goal} (same : g = .initial → g' = .initial)
    (read : lexical c g.nt src rest)
    (hit : lexical c .HTMLCloseComment src rest) : (fastTrivia c g' src).isSome = true := by
  by_cases web : Web c
  · obtain ⟨_,text,rfl,⟨w,b,rfl,ws,bs⟩,_⟩ := (closing web).mp hit
    cases w with
    | cons p _ => exact space (.inr (ws p (.head _)))
    | nil =>
      cases bs with
      | nil =>
        by_cases early : g = .initial
        · exact choices.mpr (.inr (.inr (.inr (webSpace_iff.mpr
            ⟨web,.inr (.inr (.inr ⟨rfl,same early,rfl⟩))⟩))))
        · have impossible := (noninitial_close (src := text ++ rest) early read).2
          simp at impossible
          omega
      | @more first white later _ ok _ _ =>
        change (fastTrivia c g' (47::42::((first ++ 42::47::(white ++ later)) ++
          45::45::62::(text ++ rest)))).isSome = true
        rw [List.append_assoc]
        exact block ok
  · exact False.elim (disabled web (by decide) hit)

theorem available_at {other : Goal} (same : g = .initial → other = .initial)
    (step : Longest c g src chunk rest) (skip : trivia c src rest) :
    (fastTrivia c other src).isSome = true := by
  rcases skip with w|lt|commentHit|hash|close
  · cases src with
    | nil =>
      have h := step.parts
      simp [step.nonempty] at h
    | cons p src => exact space (.inr ((white_lexical c p src rest).mp w).1)
  · obtain ⟨_,rfl,h⟩ := line.mp lt
    exact space (.inl h)
  · exact comments commentHit
  · obtain ⟨_,rfl,_⟩ := hashbang.mp hash
    obtain rfl := same (hash_goal.mp step.recognized).1
    exact choices.mpr (.inr (.inl rfl))
  · exact html same step.recognized close

theorem complete (step : Longest c g src chunk rest) (skip : trivia c src rest) :
    (fastTrivia c g src).isSome = true :=
  available_at id step skip

end Coverage

/-- Every maximal input element discarded by the declarative scanner
is returned with the identical endpoint and all original source text. -/
theorem fastTrivia_complete (step : Longest c g src chunk rest) (skip : trivia c src rest) :
    fastTrivia c g src = some (.found chunk rest step (.isTrue skip)) := by
  obtain ⟨x,eq⟩ := Option.isSome_iff_exists.mp (Coverage.complete step skip)
  cases x with
  | none no => exact False.elim (no chunk rest step)
  | found _ _ other dec =>
    obtain ⟨rfl,rfl⟩ := step.unique other
    cases dec with
    | isFalse bad => exact False.elim (bad skip)
    | isTrue => exact eq

namespace Coverage

private def Covered (c : Config) (g : Goal) (src : Source) : Prop :=
  ∃ chunk rest, Longest c g src chunk rest ∧ trivia c src rest

private theorem space_sound (h : (spaceFast c g src).isSome = true) : Covered c g src := by
  cases src with
  | nil => contradiction
  | cons p src =>
    rw [spaceFast] at h
    split at h
    · rename_i off
      split at h
      · rename_i lt
        exact ⟨_,_,ordinary_line c g off lt src,.inr (.inl (line.mpr ⟨p,rfl,lt⟩))⟩
      split at h
      · rename_i test
        have w : White p := by rwa [White,space_agreement]
        exact ⟨_,_,white_longest c g w src (fun _ => Bool.eq_false_iff.mpr off),
          .inl ((white_lexical c p src src).mpr ⟨w,rfl⟩)⟩
      · contradiction
    · contradiction

private theorem comment_sound (h : (commentFast c g src).isSome = true) : Covered c g src := by
  rcases src with _|⟨p,_|⟨q,s⟩⟩ <;> try contradiction
  have spec := linePart_spec s
  have eq := List.takeWhile_append_dropWhile (l := s) (p := linePart)
  rw [commentFast] at h
  split at h
  · rename_i start
    obtain ⟨rfl,rfl⟩ := start
    rw [← eq]
    exact ⟨_,_,single_longest spec.1 spec.2,
      .inr (.inr (.inl (TriviaAudit.comment (single.mpr ⟨_,rfl,spec.1⟩))))⟩
  split at h
  · rename_i start
    obtain ⟨rfl,rfl,rfl⟩ := start
    rw [← eq]
    exact ⟨_,_,hash_longest spec.1 spec.2,.inr (.inr (.inr (.inl (hashbang.mpr ⟨_,rfl,spec.1⟩))))⟩
  split at h
  · rename_i start
    obtain ⟨rfl,rfl,off⟩ := start
    split at h
    · contradiction
    rename_i n found
    obtain ⟨text,after,rfl,ok,_⟩ := closeAt_spec found
    have grammar : productions c .Comment = rulesComment := by
      change (if c.annexB && !c.moduleGoal then _ else _) = _
      exact ite_eq_right off
    unfold rulesComment at grammar
    exact ⟨_,_,multi_longest off ok,.inr (.inr (.inl
      ((alternatives grammar).mpr (.inl ((multi off).mpr ⟨_,rfl,ok⟩)))))⟩
  · contradiction

theorem exact_domain : (fastTrivia c g src).isSome = true ↔
    ∃ chunk rest, Longest c g src chunk rest ∧ trivia c src rest := by
  constructor
  · intro h
    rcases choices.mp h with spaceHit|commentHit|blockHit|htmlHit
    · exact space_sound spaceHit
    · exact comment_sound commentHit
    · obtain ⟨_,eq⟩ := Option.isSome_iff_exists.mp blockHit
      obtain ⟨_,_,step,skip,_⟩ := WebFast.discard eq
      exact ⟨_,_,step,skip⟩
    · obtain ⟨_,eq⟩ := Option.isSome_iff_exists.mp htmlHit
      obtain ⟨_,_,step,skip,_⟩ := webSpace_discard eq
      exact ⟨_,_,step,skip⟩
  · rintro ⟨_,_,step,skip⟩
    exact complete step skip

end Coverage

/-- Success is possible only for the exact discard operation above. -/
theorem fastTrivia_iff {x : Lexeme c g src} :
    fastTrivia c g src = some x ↔
      ∃ chunk rest step skip, x = .found chunk rest step (.isTrue skip) := by
  constructor
  · intro yes
    obtain ⟨_,_,step,skip⟩ := Coverage.exact_domain.mp (Option.isSome_iff_exists.mpr ⟨x,yes⟩)
    exact ⟨_,_,step,skip,Option.some.inj (yes.symm.trans (fastTrivia_complete step skip))⟩
  · rintro ⟨_,_,step,skip,rfl⟩
    exact fastTrivia_complete step skip

/-- Skipping trivia needs no syntactic-prefix oracle. Fixing only the
initial-position flag suffices, even when a slash begins a web block. -/
theorem transfer_trivia {first r t : Bool}
    (step : Longest c (chooseGoal first r t) src chunk rest)
    (skip : trivia c src rest) (r' t' : Bool) :
    Longest c (chooseGoal first r' t') src chunk rest := by
  have same : chooseGoal first r t = .initial → chooseGoal first r' t' = .initial := by
    cases first
    · cases r <;> cases t <;> simp [chooseGoal]
    · exact fun _ => rfl
  obtain ⟨_,_,other,_⟩ := Coverage.exact_domain.mp (Coverage.available_at same step skip)
  obtain ⟨rfl,rfl⟩ := LexicalDeterminism.trivia_agrees step other skip
  exact other

theorem independent_of_fastTrivia {first r t : Bool}
    (ok : (fastTrivia c (chooseGoal first r t) src).isSome = true) :
    ∀ {a b left right}, Longest c (chooseGoal first a b) src left right →
      ∀ a' b', Longest c (chooseGoal first a' b') src left right := by
  obtain ⟨_,_,step,skip⟩ := Coverage.exact_domain.mp ok
  intro a b left right other a' b'
  obtain ⟨rfl,rfl⟩ := LexicalDeterminism.trivia_agrees step other skip
  exact transfer_trivia step skip a' b'

/-- A miss at one probe establishes that no lexical goal with the same
initial-position flag can require discarding a maximal input element. -/
theorem fastTrivia_miss {first r t : Bool}
    (no : fastTrivia c (chooseGoal first r t) src = none) {a b : Bool}
    (step : Longest c (chooseGoal first a b) src chunk rest) : ¬trivia c src rest := by
  intro skip
  have hit := fastTrivia_complete (transfer_trivia step skip r t) skip
  rw [no] at hit
  contradiction

end Ecma262.Grammar.TriviaAudit
