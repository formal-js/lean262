module

public import Ecma262.Grammar.ASI.Operands

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.ASI.Examples
open LexicalAudit Operands ParseFailure

/-- The original token at a slash after an operand satisfying the spelling
test cannot be selected by a RegularExpressionLiteral continuation.
This includes a slash beginning a new physical line. -/
theorem noRegExp (syn : syntactic goal = true) (prev : Operand p) (last : before.getLast? = some p) :
    ¬ permits c goal args before .RegularExpressionLiteral := by
  rintro ⟨t,role,gap,d⟩
  exact (reached d (by simpa [syntaxAtoms] using syn) (original (before := before) prev).1 (mode := false) rfl
    (.inl (by simp [disjoint,edges])) (original prev).2).2 last (by simp)

/-- Only the two division goals remain, whether or not a template
substitution tail can close at this point. -/
theorem divisionContext (syn : syntactic goal = true) (prev : Operand p)
    (last : before.getLast? = some p) (ctx : lexicalContext c goal args before false r tail) :
    chooseGoal false r tail = .div ∨ chooseGoal false r tail = .divOrTail := by
  rcases ctx with first | ⟨regexp,_⟩
  · contradiction
  · have eq : r = false := Bool.eq_false_iff.mpr (fun h => noRegExp syn prev last (regexp.mp h))
    subst r
    cases tail <;> simp [chooseGoal]

/-- In particular, a numeric literal cannot follow such an operand
without an intervening token. -/
theorem noNumeric (syn : syntactic goal = true) (prev : Operand p)
    (last : before.getLast? = some p) :
    ¬ atToken c goal args before t rest role gap (some .NumericLiteral) := by
  intro d
  exact (reached d (by simpa [syntaxAtoms] using syn) (original (before := before) prev).1 (mode := false) rfl
    (.inl (by simp [disjoint,edges])) (original prev).2).2 last (by simp)

/-- Possible starts of continuations in the statement-list examples. -/
def Continuation (t : Token) : Prop :=
  t.text = [47] ∨ t.text = [47,61] ∨ t.text = [40] ∨ t.text = [91] ∨
  t.text = [43] ∨ t.text = [45] ∨ ∃ tail, t.text = 96 :: tail

private theorem not_identifier (start : Continuation t)
    (d : Reaches c t rest env parent body before role gap kind) :
    kind ≠ some .IdentifierName := by
  have bad : ∀ {rho params}, ¬Derives c rho [.call .IdentifierName params] (input t.text) [] := by
    rintro rho params ⟨lex⟩
    have excluded : ∃ x xs, t.text = x :: xs ∧
        Closed c [.IdentifierName,.IdentifierStart,.IdentifierStartChar,.UnicodeIDStart] x := by
      rcases start with h|h|h|h|h|h|⟨xs,h⟩ <;> exact ⟨_,_,h,rfl⟩
    obtain ⟨x,xs,eq,closed⟩ := excluded
    exact Closed.noStart closed lex rfl (t := ⟨[x],false,[]⟩) (tail := input xs) (by rw [eq];rfl) rfl
  induction d with
  | word => intro h; contradiction
  | token lex => intro h; cases h; exact bad lex
  | prior _ _ ih | take _ ih | call _ _ _ _ ih | restricted _ ih => exact ih

/-- After an operand, such a continuation never crosses a restricted
production. This conclusion is independent of the following tokens. -/
theorem notRestricted (syn : syntactic goal = true) (prev : Operand p)
    (last : before.getLast? = some p) (start : Continuation t) :
    ¬ restrictedToken c goal args before t rest := by
  rintro ⟨role,kind,d⟩
  have target : wanted true (t.text.map Fin.val) kind = true := by
    cases kind with
    | none => rcases start with h|h|h|h|h|h|⟨xs,h⟩ <;> rw [h] <;> rfl
    | some nt =>
      have ne : nt ≠ .IdentifierName := fun h => not_identifier start d (congrArg some h)
      simp [wanted,ne]
  exact (reached d (by simpa [syntaxAtoms] using syn) (original (before := before) prev).1 target (.inl (by simp [disjoint,edges])) (original prev).2).2
    last (fun _ => rfl)

/-- There is no insertion when the grammar admits the continuation,
even if a line terminator precedes it. -/
theorem noInsertion (syn : syntactic goal = true) (prev : Operand p)
    (last : before.getLast? = some p) (start : Continuation t)
    (allowedHere : allowed c goal args before t rest) :
    ¬ BeforeToken c goal args before t rest role := by
  intro site
  cases site with
  | offending bad _ => exact bad allowedHere
  | restricted possible _ => exact notRestricted syn prev last start possible

end Ecma262.Grammar.ASI.Examples
