module

public import Ecma262.Grammar.LexicalDeterminism.Observation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.LexicalDeterminism
open ASI LexicalAudit Chart.Failure

/-- The two-token sites at which a virtual semicolon between the
tokens could change whether an earlier token was offending. -/
def Sensitive (t u : Token) : Prop :=
  u.lineBefore = true ∧
    ((t.text.map Fin.val = [108,101,116] ∧ u.text.map Fin.val = [91]) ∨
     ((t.text.map Fin.val = [97,115,121,110,99] ∨
       t.text.map Fin.val = [117,115,105,110,103]) ∧ u.text.map Fin.val = [111,102]))

private theorem head_of_split {p : Pair} (h : Split src xs ys)
    (eq : xs = u :: tail) (word : u.text.map Fin.val = p.second) : ∃ ts, ys = u :: ts := by
  induction h with
  | first mark _ _ _ =>
    cases eq
    rw [word] at mark
    cases p <;> contradiction
  | discard _ ih => exact ih eq
  | emitted _ => cases eq; exact ⟨_,rfl⟩

private theorem first_pair {p : Pair} (hit : p.matches t (u :: tail) = true)
    (site : BeforeToken c goal args (before ++ [t]) u tail role) : Sensitive t u := by
  obtain ⟨first,_,_,same,second,restricted⟩ := (Pair.match_iff ..).mp hit
  cases same
  have firstNe : t.text ≠ [41] := by
    intro eq
    rw [eq] at first
    cases p <;> contradiction
  have secondNe : u.text ≠ [125] := by
    intro eq
    rw [eq] at second
    cases p <;> contradiction
  have line : u.lineBefore = true := by
    cases site with
    | restricted _ ok => exact (Bool.and_eq_true_iff.mp ok).2
    | offending _ ok =>
      have paren : afterRightParen (before ++ [t]) = false := by
        simp [afterRightParen,firstNe]
      simpa [paren,secondNe] using (Bool.and_eq_true_iff.mp ok).2
  refine ⟨line,?_⟩
  cases p with
  | asyncFunction => exact Bool.noConfusion (line.symm.trans (restricted rfl))
  | asyncOf => exact .inr ⟨.inl first,second⟩
  | usingOf => exact .inr ⟨.inr first,second⟩
  | letBracket => exact .inl ⟨first,second⟩

private theorem semi_false (p : Pair) (t : Token) (ts : Stream) :
    p.matches t (semi :: ts) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨_,_,_,eq,h,_⟩ := (Pair.match_iff ..).mp yes
  cases eq
  cases p <;> contradiction

private theorem empty_false (p : Pair) (t : Token) : p.matches t [] = false := by
  apply Bool.eq_false_iff.mpr
  simp [Pair.match_iff]

theorem observation_change
    (steps : Steps c goal args (before ++ [t]) xs out ms rs)
    (diff : ¬Stable t out xs) :
    ∃ u tail rest, xs = u :: tail ∧ ms = true :: false :: rest ∧ Sensitive t u ∧
      ∃ p : Pair, u.text.map Fin.val = p.second := by
  generalize eq : before ++ [t] = prefixTokens at steps
  cases steps with
  | finish => exact False.elim (diff fun _ => rfl)
  | eof => exact False.elim (diff fun p => (semi_false ..).trans (empty_false ..).symm)
  | copy => exact False.elim (diff (stable_cons _ _ _ _))
  | @insert _ u tail _ _ _ _ _ site _ =>
    subst prefixTokens
    have yes : ∃ p : Pair, p.matches t (u :: tail) = true := by
      apply Classical.byContradiction
      intro none
      apply diff
      intro p
      rw [semi_false, Bool.eq_false_iff.mpr (fun h => none ⟨p,h⟩)]
    obtain ⟨p,hit⟩ := yes
    obtain ⟨_,_,_,eq,h,_⟩ := (Pair.match_iff ..).mp hit
    cases eq
    exact ⟨_,_,_,rfl,rfl,first_pair hit site,p,h⟩

/-- Opposite choices at the same source cursor force the precise
adjacent-token and mask pattern. The restrictive rule is ruled out by
the actual role path and preservation of the pre-insertion lookahead. -/
theorem conflict (syn : syntactic goal = true)
    (a : Scan c false [] gs src xs) (b : Scan c false [] hs src ys)
    (allowedHere : allowed c goal args before t out)
    (copy : ¬mandatory c goal args before t xs)
    (next : Steps c goal args (before ++ [t]) xs out ms rs)
    (insert : BeforeToken c goal args before t ys role)
    (paths : Paths c goal args before (semi :: t :: out') (role :: roles')) :
    ∃ u us vs tail, xs = u :: us ∧ ys = u :: vs ∧ ms = true :: false :: tail ∧
      Sensitive t u := by
  have stable := scan_observations a b t
  cases insert with
  | restricted possible ok =>
    exact False.elim (copy (restricted_forces syn paths possible ok stable.symm))
  | offending no _ =>
    have diff : ¬Stable t out xs := fun same =>
      no (allow_transport syn allowedHere (same.trans stable))
    obtain ⟨u,us,tail,rfl,eq,test,p,word⟩ := observation_change next diff
    obtain ⟨vs,same⟩ : ∃ vs, ys = u :: vs := by
      rcases scan_split a b with same|split
      · exact ⟨_,same.symm⟩
      · exact head_of_split split rfl word
    exact ⟨u,us,vs,tail,rfl,same,eq,test⟩

end Ecma262.Grammar.LexicalDeterminism
