module

public import Ecma262.Runtime.DynamicEarlyAuditLexBoundaryRules

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.LexBoundary
open Grammar
set_option maxRecDepth 8192

/-- At the very end of an input element, the lookahead on `?.` can
distinguish a decimal digit from any other continuation, including EOF. -/
def Agrees (left right : Stream) : Prop :=
  ahead [.word DecimalDigit] left = ahead [.word DecimalDigit] right

variable {c : Config} {ρ : Env} {atoms : List Atom} {ts rest : Stream}
  {left right before part : Stream} {guarded : Bool}

private theorem align {alts : List (List Look)} (agree : Agrees left right)
    (ok : alts.all (test guarded)) (alive : guarded → before ≠ []) :
    alts.any (fun a => ahead a (before ++ left)) =
    alts.any (fun a => ahead a (before ++ right)) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,List.any_eq_true]
  apply exists_congr
  intro a
  apply and_congr_right
  intro mem
  have good := List.all_eq_true.mp ok _ mem
  unfold test at good
  split at good <;> try contradiction
  cases before with
  | cons x xs => rfl
  | nil =>
    rcases Bool.or_eq_true_iff.mp good with yes|digits
    · exact (alive yes rfl).elim
    · cases beq_iff_eq.mp digits
      unfold Agrees at agree
      rw [List.nil_append,List.nil_append,agree]

private theorem through (next : Derivation c (productions c) ρ atoms ts rest)
    (matched : ts = part ++ rest) (alive : guarded → before ≠ []) :
    (guarded || atoms.any required) → part ++ before ≠ [] := by
  intro yes empty
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp empty
  rcases Bool.or_eq_true_iff.mp yes with g|m
  · exact alive g rfl
  · have h := positive next m
    rw [matched,List.nil_append] at h
    exact Nat.lt_irrefl _ h

private theorem suffixPart {other : Stream} (eq : ts = part ++ rest) (tail : ts = other ++ rest) :
    part = other := List.append_cancel_right (eq.symm.trans tail)

/-- Transport a lexical derivation, retaining the exact spelling of each
matched subproduction. A protected goal requires one unchanged character
in its continuation. The grammar certificate proves that this requirement
is inherited or supplied by the unprocessed remainder of a rule. -/
theorem transfer (d : Derivation c (productions c) ρ atoms ts rest)
    (ok : valid guarded atoms) (agree : Agrees left right)
    (matched : ts = part ++ rest) (leftover : rest = before ++ left)
    (alive : guarded → before ≠ []) :
    Derives c ρ atoms (part ++ (before ++ right)) (before ++ right) := by
  induction d generalizing guarded part before with
  | done =>
    have eq : part = [] := suffixPart matched rfl
    subst part
    exact ⟨.done⟩
  | @chars text _ _ _ _ ps eq next ih =>
    obtain ⟨sub,tail⟩ := next.suffix
    have eq' : part = input ps ++ sub := suffixPart matched (by rw [tail,List.append_assoc])
    subst part
    obtain ⟨proof⟩ := ih (guarded := guarded) (Bool.and_eq_true_iff.mp ok).2 tail leftover alive
    rw [List.append_assoc]
    exact ⟨.chars eq proof⟩
  | @char _ _ _ _ k p fits next ih =>
    obtain ⟨sub,tail⟩ := next.suffix
    have eq : part = ⟨[p],false,[]⟩ :: sub := suffixPart matched
      (congrArg (⟨[p],false,[]⟩ :: ·) tail)
    subst part
    obtain ⟨proof⟩ := ih (guarded := guarded) (Bool.and_eq_true_iff.mp ok).2 tail leftover alive
    exact ⟨.char fits proof⟩
  | noLT | word | token =>
    have bad := (Bool.and_eq_true_iff.mp ok).1
    contradiction
  | look look next ih =>
    obtain ⟨tests,more⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨proof⟩ := ih (guarded := guarded) more matched leftover alive
    refine ⟨.look ?_ proof⟩
    rw [matched,leftover,← List.append_assoc] at look
    rw [← look,← List.append_assoc]
    exact (align agree tests (through next matched alive)).symm
  | skip _ ih =>
    obtain ⟨proof⟩ := ih (guarded := guarded) (Bool.and_eq_true_iff.mp ok).2 matched leftover alive
    exact ⟨.skip proof⟩
  | take _ ih =>
    obtain ⟨proof⟩ := ih (guarded := guarded) ok matched leftover alive
    exact ⟨.take proof⟩
  | @call nt rule env args chunk tail body rest member enabled sub check next inner later =>
    obtain ⟨front,eq⟩ := next.suffix
    have partEq : part = chunk ++ front := suffixPart matched (by rw [eq,List.append_assoc])
    subst part
    obtain ⟨allowed,more⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨cat,guard⟩ := Bool.and_eq_true_iff.mp allowed
    have needed : protectedEnd nt → front ++ before ≠ [] := by
      intro yes
      apply through next eq alive
      simp only [yes,Bool.not_true,Bool.false_or] at guard
      exact guard
    obtain ⟨h⟩ := later (guarded := guarded) more eq leftover alive
    have htail : tail = (front ++ before) ++ left := by rw [eq,leftover,List.append_assoc]
    obtain ⟨k⟩ := inner (guarded := protectedEnd nt) (checked_rule cat member)
      (part := chunk) rfl htail needed
    rw [List.append_assoc front] at k
    rw [List.append_assoc]
    exact ⟨.call member enabled k check h⟩

variable {src endPos old new tail : Source} {nt : NT}

private theorem splice (tag : category nt) (guard : protectedEnd nt = false)
    (agree : Agrees (input old) (input new))
    (read : lexical c nt (src ++ old) (endPos ++ old)) :
    lexical c nt (src ++ new) (endPos ++ new) := by
  have append (x y : Source) : input (x ++ y) = input x ++ input y := List.map_append
  unfold lexical at read ⊢
  rw [append,append] at read ⊢
  obtain ⟨d⟩ := read
  obtain ⟨chunk,h⟩ := d.suffix
  rw [← List.append_assoc] at h
  have eq := List.append_cancel_right h
  rw [eq,List.append_assoc]
  exact transfer d (guarded := false) (part := chunk) (before := input endPos)
    (by simp [valid,checked,tag,guard]) agree (by rw [eq,List.append_assoc]) rfl (by simp)

/-- Lexical recognition up to a fixed boundary is invariant under
replacement of continuations that agree on the decimal lookahead. -/
theorem lexical_iff (tag : category nt) (guard : protectedEnd nt = false)
    (agree : Agrees (input old) (input new)) :
    lexical c nt (src ++ old) (endPos ++ old) ↔ lexical c nt (src ++ new) (endPos ++ new) :=
  ⟨splice tag guard agree, splice tag guard (Eq.symm agree)⟩

def Safe (tail : Source) : Prop := ahead [.word DecimalDigit] (input tail) = false

theorem safe_cons (p : CodePoint) (tail : Source) :
    Safe (p :: tail) ↔ [p.val] ∉ DecimalDigit := by
  simp [Safe,ahead,input]

theorem safe_lf (more : Source) : Safe (10 :: more) := rfl
theorem safe_brace (more : Source) : Safe (125 :: more) := rfl

theorem append_iff (tag : category nt) (guard : protectedEnd nt = false) (safe : Safe tail) :
    lexical c nt (src ++ tail) (endPos ++ tail) ↔ lexical c nt src endPos := by
  simpa only [List.append_nil] using
    lexical_iff (c := c) (src := src) (endPos := endPos) (old := tail) (new := []) tag guard safe

theorem goal (g : Goal) (safe : Safe tail) :
    lexical c g.nt (src ++ tail) (endPos ++ tail) ↔ lexical c g.nt src endPos :=
  append_iff (by cases g <;> rfl) (by cases g <;> rfl) safe

theorem trivia_iff (safe : Safe tail) :
    trivia c (src ++ tail) (endPos ++ tail) ↔ trivia c src endPos := by
  unfold trivia
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))) <;> exact append_iff rfl rfl safe

/-- No hypothesis about the fragment's final character is needed for
recognition of a fixed extent. Maximality is a separate question. -/
theorem body (g : Goal) :
    (lexical c g.nt (src ++ [125]) (endPos ++ [125]) ↔ lexical c g.nt src endPos) ∧
    (trivia c (src ++ [125]) (endPos ++ [125]) ↔ trivia c src endPos) :=
  ⟨goal g (safe_brace []), trivia_iff (safe_brace [])⟩

theorem parameters (g : Goal) (more : Source) :
    (lexical c g.nt (src ++ [10,41,32,123] ++ more) (endPos ++ [10,41,32,123] ++ more) ↔
      lexical c g.nt src endPos) ∧
    (trivia c (src ++ [10,41,32,123] ++ more) (endPos ++ [10,41,32,123] ++ more) ↔
      trivia c src endPos) := by
  simp only [List.append_assoc]
  exact ⟨goal g (safe_lf _), trivia_iff (safe_lf _)⟩

end Ecma262.Runtime.DynamicEarlyAudit.LexBoundary
