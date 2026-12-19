module

public import Ecma262.Grammar.TriviaAudit.Fast
public import Ecma262.Grammar.Chart.Lexer.Longest

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TriviaAudit
open Chart

private def lineLexeme (c : Config) (g : Goal) (s : Source) : Lexeme c g (47::47::s) :=
  let chunk := s.takeWhile linePart
  let rest := s.dropWhile linePart
  let ok := linePart_spec s
  have eq : chunk ++ rest = s := List.takeWhile_append_dropWhile
  .found (47::47::chunk) rest (by
    have h := single_longest (c := c) (g := g) ok.1 ok.2
    exact eq ▸ h)
    (.isTrue (Or.inr (Or.inr (Or.inl (comment (single.mpr ⟨chunk,by rw [eq],ok.1⟩))))))

private def hashLexeme (c : Config) (s : Source) : Lexeme c .initial (35::33::s) :=
  let chunk := s.takeWhile linePart
  let rest := s.dropWhile linePart
  let ok := linePart_spec s
  have eq : chunk ++ rest = s := List.takeWhile_append_dropWhile
  .found (35::33::chunk) rest (by
    have h := hash_longest (c := c) ok.1 ok.2
    exact eq ▸ h)
    (.isTrue (Or.inr (Or.inr (Or.inr (Or.inl (hashbang.mpr ⟨chunk,by rw [eq],ok.1⟩))))))

private def blockLexeme (c : Config) (g : Goal) (s : Source) (ordinary : ¬Web c)
    (n : Nat) (found : closeAt 0 s = some n) : Lexeme c g (47::42::s) := by
  have grammar : productions c .Comment = rulesComment := by
    change (if c.annexB && !c.moduleGoal then _ else _) = _
    exact ite_eq_right ordinary
  unfold rulesComment at grammar
  have eq := (closeAt_split found).1
  have clean := (closeAt_split found).2
  refine .found (47::42::(s.take n ++ [42,47])) (s.drop (n+2)) ?_ (.isTrue ?_)
  · have lex := multi_longest (c := c) (g := g) (rest := s.drop (n+2)) ordinary clean
    rw [← eq] at lex
    exact lex
  · exact .inr (.inr (.inl ((alternatives grammar).mpr
      (.inl ((multi ordinary).mpr ⟨_,by rw [← eq],clean⟩)))))

/-- Recognition carries both maximality and the decision to discard.
A miss, including an unterminated block, requests the normal chart. -/
def commentFast (c : Config) (g : Goal) : (s : Source) → Option (Lexeme c g s)
  | p :: q :: s =>
    if h : p = 47 ∧ q = 47 then
      some (by rw [h.1,h.2]; exact lineLexeme c g s)
    else if h : p = 35 ∧ q = 33 ∧ g = .initial then
      some (by rw [h.1,h.2.1,h.2.2]; exact hashLexeme c s)
    else if h : p = 47 ∧ q = 42 ∧ (c.annexB && !c.moduleGoal) ≠ true then
      match found : closeAt 0 s with
      | none => none
      | some n => some (by rw [h.1,h.2.1]; exact blockLexeme c g s h.2.2 n found)
    else none
  | _ => none

end Ecma262.Grammar.TriviaAudit
