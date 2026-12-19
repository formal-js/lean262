module

public import Ecma262.Grammar.LexicalDeterminism.Semicolon
public import Ecma262.Grammar.LexicalDeterminism.Trivia

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.LexicalDeterminism
open ASI LexicalAudit

theorem mark_second {u : Token} (mark : boundary (u.text.map Fin.val) = true)
    (p : Pair) : u.text.map Fin.val ≠ p.second := by
  intro eq
  rw [eq] at mark
  cases p <;> contradiction

/-- Even changing both lexical goal flags at every position preserves
all four possible second-token observations. Trivia is the same,
and the only variable lexemes have nonmatching initial characters. -/
theorem scan_observations (a : Scan c first pending gs src xs)
    (b : Scan c first pending hs src ys) (t : Token) : Stable t xs ys := by
  induction a generalizing hs ys with
  | endOfInput =>
    cases b with
    | endOfInput => exact fun _ => rfl
    | discard step _ _ | emit step _ _ =>
      exact False.elim (Nat.not_lt_zero _ (ParseFailure.shorter step))
  | discard step skip next ih =>
    cases b with
    | endOfInput => exact False.elim (Nat.not_lt_zero _ (ParseFailure.shorter step))
    | discard other _ more =>
      obtain ⟨rfl,rfl⟩ := trivia_agrees step other skip
      exact ih more
    | emit other keep _ =>
      obtain ⟨_,rfl⟩ := trivia_agrees step other skip
      exact False.elim (keep skip)
  | @emit first r template s chunk rest gs xs pending step keep next _ =>
    cases b with
    | endOfInput => exact False.elim (Nat.not_lt_zero _ (ParseFailure.shorter step))
    | discard other skip _ =>
      obtain ⟨_,rfl⟩ := trivia_agrees other step skip
      exact False.elim (keep skip)
    | @emit _ _ _ _ text tail _ ys _ other _ _ =>
      by_cases eq : chunk = text
      · subst text
        exact stable_cons _ _ _ _
      · have left : ∀ p : Pair, chunk.map Fin.val ≠ p.second :=
          mark_second (u := ⟨chunk,containsLT pending,pending⟩) (Chart.StableGoal.changed step other eq)
        have right : ∀ p : Pair, text.map Fin.val ≠ p.second :=
          mark_second (u := ⟨text,containsLT pending,pending⟩) (Chart.StableGoal.changed other step (Ne.symm eq))
        intro p
        apply Bool.eq_iff_iff.mpr
        simp [Pair.match_iff,left,right]

/-- The same maximal-munch scan up to the first genuinely different
input element. A discarded element never causes such a split. -/
inductive Split : Source → Stream → Stream → Prop
  | first (special : boundary (x.map Fin.val) = true)
      (different : x ≠ y) (left : src = x ++ xs) (right : src = y ++ ys) :
      Split src (⟨x,containsLT pending,pending⟩ :: a) (⟨y,containsLT pending,pending⟩ :: b)
  | discard (next : Split rest a b) : Split (skip ++ rest) a b
  | emitted (next : Split rest a b) :
      Split (chunk ++ rest) (⟨chunk,containsLT pending,pending⟩ :: a)
        (⟨chunk,containsLT pending,pending⟩ :: b)

theorem scan_split (a : Scan c first pending gs src xs)
    (b : Scan c first pending hs src ys) : xs = ys ∨ Split src xs ys := by
  induction a generalizing hs ys with
  | endOfInput =>
    cases b with
    | endOfInput => exact .inl rfl
    | discard step _ _ | emit step _ _ =>
      exact False.elim (Nat.not_lt_zero _ (ParseFailure.shorter step))
  | discard step skip next ih =>
    cases b with
    | endOfInput => exact False.elim (Nat.not_lt_zero _ (ParseFailure.shorter step))
    | discard other _ more =>
      obtain ⟨rfl,rfl⟩ := trivia_agrees step other skip
      rcases ih more with same|diff
      · exact .inl same
      · rw [step.parts]; exact .inr (.discard diff)
    | emit other keep _ =>
      obtain ⟨_,rfl⟩ := trivia_agrees step other skip
      exact False.elim (keep skip)
  | @emit first r template s chunk rest gs xs pending step keep next ih =>
    cases b with
    | endOfInput => exact False.elim (Nat.not_lt_zero _ (ParseFailure.shorter step))
    | discard other skip _ =>
      obtain ⟨_,rfl⟩ := trivia_agrees other step skip
      exact False.elim (keep skip)
    | @emit _ _ _ _ text tail _ ys _ other _ more =>
      by_cases eq : chunk = text
      · subst text
        have eq := List.append_cancel_left (step.parts.symm.trans other.parts)
        subst tail
        rcases ih more with same|diff
        · subst ys; exact .inl rfl
        · rw [step.parts]; exact .inr (.emitted diff)
      · exact .inr (.first (Chart.StableGoal.changed step other eq) eq step.parts other.parts)

end Ecma262.Grammar.LexicalDeterminism
