module

public import Ecma262.Grammar.ParseFailure

@[expose] public section

namespace Ecma262.Grammar.ParseFailure

/-- A checked negative FIRST-set certificate. Each nominated nonterminal
must exclude the code point on every alternative. Ignoring constraints
such as guarded productions is safe here because it only demands more
exclusions. This also handles the lexical subderivations of token atoms. -/
def excludesFirst (excluded : List NT) (p : CodePoint) : List Atom → Bool
  | .call nt _ :: _ | .token nt _ :: _ => excluded.contains nt
  | .word (x :: _) :: _ | .chars (x :: _) :: _ => x != p.val
  | .char k :: _ => !k.accepts p
  | .noLT :: rest | .look .. :: rest | .chars [] :: rest => excludesFirst excluded p rest
  | .opt (.call nt _) :: rest => excluded.contains nt && excludesFirst excluded p rest
  | _ => false

def Closed (c : Config) (excluded : List NT) (p : CodePoint) : Bool :=
  excluded.all fun nt => (productions c nt).all fun r => excludesFirst excluded p r.rhs

theorem Closed.noStart {t : Token}
    (closed : Closed c excluded p)
    (d : Derivation c (productions c) ρ body ts rest)
    (impossible : excludesFirst excluded p body)
    (first : ts = t :: tail) (text : t.text = p :: suffix) : False := by
  induction d generalizing t tail suffix with
  | done => contradiction
  | @chars spelling _ body ts _ ps h _ ih =>
    cases ps with
    | nil =>
      rw [← h] at impossible
      exact ih impossible first text
    | cons x xs =>
      cases first
      simp at text
      rw [← h] at impossible
      simp [excludesFirst,text.1] at impossible
  | word h _ _ =>
    cases first
    rw [← h,text] at impossible
    simp [excludesFirst] at impossible
  | char accepted _ _ =>
    cases first
    simp at text
    simp [excludesFirst,← text.1,accepted] at impossible
  | noLT _ _ ih | look _ _ ih => exact ih impossible first text
  | @skip _ _ _ _ a _ ih =>
    cases a <;> try contradiction
    exact ih (Bool.and_eq_true_iff.mp impossible).2 first text
  | @take _ a _ _ _ _ ih =>
    cases a <;> try contradiction
    exact ih (Bool.and_eq_true_iff.mp impossible).1 first text
  | call rule _ _ _ _ ih _ =>
    have rules := List.all_eq_true.mp closed _ (List.contains_iff_mem.mp impossible)
    exact ih (List.all_eq_true.mp rules _ rule) first text
  | token _ _ sub _ =>
    cases first
    exact sub (t := ⟨[p],false,[]⟩) (tail := input suffix) impossible
      (by rw [text]; rfl) rfl

theorem Closed.noLexical (closed : Closed c excluded p) (bad : nt ∈ excluded) :
    ¬ lexical c nt (p :: tail) rest := by
  rintro ⟨d⟩
  exact Closed.noStart closed d (List.contains_iff_mem.mpr bad) (t := ⟨[p],false,[]⟩)
    (tail := input tail) rfl rfl

end Ecma262.Grammar.ParseFailure
