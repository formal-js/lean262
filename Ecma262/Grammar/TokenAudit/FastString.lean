module

public import Ecma262.Grammar.TokenAudit.FastString.Complete

@[expose] public section

namespace Ecma262.Grammar.TokenAudit

/-- A successful fast path returns a proof-carrying input element.
Failure delegates the entire unchanged source to the normal lexer. -/
def stringFast (c : Config) (g : Goal) (src : Source) : Option (Chart.Lexeme c g src) :=
  match src with
  | [] => none
  | q::tail =>
    if quote : q = 34 ∨ q = 39 then
      match hit : FastString.scan q tail 0 with
      | none => none
      | some (n,rest) =>
        some (.found (q::tail.take n) rest (FastString.found quote hit)
          (.isFalse (FastString.keep quote)))
    else none

namespace FastString
variable {q : CodePoint} {c : Config} {g : Goal} {text rest : Source}

theorem present {src : Source} (g : Goal) (read : lexical c .StringLiteral src rest) :
    ∃ chunk step keep, stringFast c g src = some (.found chunk rest step (.isFalse keep)) := by
  obtain ⟨q,tail,rfl,quote,bodyRead⟩ := starts read
  obtain ⟨n,ok⟩ := complete quote bodyRead 0
  rw [stringFast,dite_eq_left (show q = 34 ∨ q = 39 from quote)]
  split
  · rename_i no; rw [ok] at no; contradiction
  · rename_i _ _ hit
    rw [ok] at hit
    cases hit
    exact ⟨_,found quote ok,keep quote,rfl⟩

theorem stringFast_iff {src : Source} :
    (stringFast c g src).isSome = true ↔ ∃ rest, lexical c .StringLiteral src rest := by
  constructor
  · cases src with
    | nil => intro h; contradiction
    | cons p tail =>
      rw [stringFast]
      split
      · rename_i quote
        split
        · intro h; contradiction
        · rename_i n r hit
          exact fun _ => ⟨r,(only quote).mp (found (g := g) quote hit).recognized⟩
      · intro h;contradiction
  · rintro ⟨_,read⟩
    obtain ⟨_,_,_,eq⟩ := present g read
    rw [eq];rfl

/-- Exact token spelling and residual source for every grammar alternative.
The scanner neither crosses a valid closing quote nor skips a valid form. -/
theorem split_iff {src chunk : Source} :
    (stringFast c g src).bind Chart.Lexeme.split? = some (chunk,rest) ↔
      src = chunk ++ rest ∧ lexical c .StringLiteral src rest := by
  constructor
  · intro split
    have yes : (stringFast c g src).isSome := by
      cases h : stringFast c g src <;> rw [h] at split <;> first | rfl | contradiction
    obtain ⟨_,read⟩ := stringFast_iff.mp yes
    obtain ⟨_,step,_,eq⟩ := present g read
    rw [eq] at split
    cases split
    exact ⟨step.parts,read⟩
  · rintro ⟨eq,read⟩
    obtain ⟨_,step,_,hit⟩ := present g read
    rw [hit,List.append_cancel_right (eq.symm.trans step.parts)]
    rfl

theorem plainScan (clean : ∀ p ∈ text, p ≠ q ∧ p ≠ 10 ∧ p ≠ 13 ∧ p ≠ 92) (i : Nat) :
    scan q (text ++ q::rest) i = some (i + text.length + 1,rest) := by
  induction text generalizing i with
  | nil => rw [List.nil_append,scan,loop.eq_def];simp
  | cons p ps ih =>
    obtain ⟨diff,lf,cr,slash⟩ := clean p (.head _)
    rw [List.cons_append,scan,loop.eq_def]
    dsimp only
    rw [ite_eq_right diff,ite_eq_right (not_or_intro lf cr),ite_eq_left slash,←scan,
      ih (fun x mem => clean x (.tail p mem)) (i + 1),List.length_cons]
    rw [show i + 1 + ps.length = i + (ps.length + 1) by omega]

/-- Every unescaped body, even one containing surrogate code points,
the other quotation mark, LS or PS, takes the certified fast path. -/
theorem plain (quote : Quote q) (clean : ∀ p ∈ text, p ≠ q ∧ p ≠ 10 ∧ p ≠ 13 ∧ p ≠ 92) :
    ∃ step keep, stringFast c g (q::(text ++ q::rest)) =
      some (.found (q::(text ++ [q])) rest step (.isFalse keep)) := by
  have ok := plainScan (rest := rest) clean 0
  have h := (found (c := c) (g := g) quote ok).recognized
  obtain ⟨chunk,step,keep,hit⟩ := present g ((only quote).mp h)
  have eq : (q::(text ++ [q])) ++ rest = chunk ++ rest := by
    rw [←step.parts];simp
  cases List.append_cancel_right eq
  exact ⟨step,keep,hit⟩

/-- Both quotes, embedded escapes and CRLF continuation, with the
first non-literal code point left untouched. -/
theorem examples (c : Config) (g : Goal) :
    (stringFast c g [34,8232,39,8233,92,34,34,43]).bind Chart.Lexeme.split? =
      some ([34,8232,39,8233,92,34,34],[43]) ∧
    (stringFast c g [39,92,13,10,92,92,92,113,39,39]).bind Chart.Lexeme.split? =
      some ([39,92,13,10,92,92,92,113,39],[39]) ∧
    (stringFast c g [39,39]).bind Chart.Lexeme.split? = some ([39,39],[]) ∧
    stringFast c g [39,10,39] = none ∧ stringFast c g [34,92,34] = none ∧
    stringFast c g [34,13,34] = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Fixed-width hex, a surrogate escape, a leading-zero escape of
U+10FFFF, and the first rejected value above it. -/
theorem unicode_examples (c : Config) (g : Goal) :
    (stringFast c g [34,92,120,70,102,92,117,68,56,48,48,34,59]).bind Chart.Lexeme.split? =
      some ([34,92,120,70,102,92,117,68,56,48,48,34],[59]) ∧
    (stringFast c g [39,92,117,123,48,49,48,70,70,70,70,125,39,47]).bind Chart.Lexeme.split? =
      some ([39,92,117,123,48,49,48,70,70,70,70,125,39],[47]) ∧
    stringFast c g [39,92,117,123,49,49,48,48,48,48,125,39] = none ∧
    stringFast c g [39,92,117,123,125,39] = none ∧
    stringFast c g [39,92,117,123,48,95,48,125,39] = none ∧
    stringFast c g [39,92,117,48,48,48,39] = none ∧
    stringFast c g [39,92,120,49,71,39] = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem decimal_examples (c : Config) (g : Goal) :
    extraWidth 48 [56] = some 0 ∧ extraWidth 48 [48] = some 1 ∧
    extraWidth 51 [55,55] = some 2 ∧ extraWidth 52 [55,55] = some 1 ∧
    extraWidth 56 [55] = some 0 ∧
    (stringFast c g [34,92,48,57,92,51,55,55,92,52,55,55,34,43]).bind Chart.Lexeme.split? =
      some ([34,92,48,57,92,51,55,55,92,52,55,55,34],[43]) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end FastString
end Ecma262.Grammar.TokenAudit
