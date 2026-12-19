module

public import Ecma262.Grammar.Chart.Prefix.Levels

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart.Prefix.Levels
open LexicalAudit

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {x y z n : Int} {k : Kind} {ts us : Stream} {body : List Atom}
  {c : Config} {env : Env}

theorem step (ok : check k (a :: body) x y) :
    neutral k a = true ∧ (action k a).1 ≤ x ∧ check k body (x + (action k a).2) y := by
  simpa [check,and_assoc] using ok

theorem single (ok : check k (a :: body) x y) :
    check k [a] x (x + (action k a).2) := by
  obtain ⟨u,v,_⟩ := step ok
  simp [check,u,v]

private theorem shift (ok : check k body x y) (ge : 0 ≤ n) :
    check k body (x + n) (y + n) := by
  induction body generalizing x with
  | nil => cases beq_iff_eq.mp ok; simp [check]
  | cons a rhs ih =>
    obtain ⟨u,v,w⟩ := step ok
    have h := ih w
    simp only [check,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨u,by omega⟩,?_⟩
    rwa [show x + n + (action k a).2 = x + (action k a).2 + n by omega]

theorem rule (syn : syntactic nt = true) (member : r ∈ productions c nt)
    (ge : (entry k nt).1 ≤ x) : check k r.rhs x (x + (entry k nt).2) := by
  have index : nt.ctorIdx ∈ List.range' NT.IdentifierReference.ctorIdx
      (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx) := by
    have bounds := of_decide_eq_true syn
    simp only [List.mem_range'_1]
    omega
  have rows := List.all_eq_true.mp (checked k c) _ index
  have inv : NT.ofNat nt.ctorIdx = nt := by cases nt <;> rfl
  rw [inv] at rows
  have ok := shift (n := x - (entry k nt).1) (List.all_eq_true.mp rows _ member) (by omega)
  rw [show (entry k nt).1 + (x - (entry k nt).1) = x by omega,
    show (entry k nt).1 + (entry k nt).2 + (x - (entry k nt).1) = x + (entry k nt).2 by omega] at ok
  exact ok

def label (k : Kind) (t : Token) := physical k (t.text.map Fin.val)

/-- Each consumed token has the required incoming level, even inside a
subproduction whose last lookahead tests its enclosing continuation. -/
inductive Walk (k : Kind) : Int → Int → Stream → Prop
  | nil : Walk k i i []
  | cons (ok : (label k t).1 ≤ i) (tail : Walk k (i + (label k t).2) j tokens) :
      Walk k i j (t::tokens)

theorem Walk.append (left : Walk k x y ts) (right : Walk k y z us) :
    Walk k x z (ts ++ us) := by
  induction left with
  | nil => exact right
  | cons ok _ ih => exact .cons ok (ih right)

private theorem derived (d : Derivation c (productions c) env body ts rest)
    (syntaxOK : body.all syntaxAtoms = true) (ok : check k body x y) :
    Walk k x y (d.forest.flatMap Node.span) := by
  induction d generalizing x y with
  | done => cases beq_iff_eq.mp ok; exact .nil
  | char | chars => simp [syntaxAtoms] at syntaxOK
  | word text _ ih =>
    obtain ⟨_,bound,more⟩ := step ok
    rw [action,←text] at bound more
    exact .cons bound (ih (Bool.and_eq_true_iff.mp syntaxOK).2 more)
  | token sub _ _ ih =>
    obtain ⟨syn,next⟩ := Bool.and_eq_true_iff.mp syntaxOK
    obtain ⟨_,bound,more⟩ := step ok
    rw [action,← token syn sub] at bound more
    exact .cons bound (ih next more)
  | noLT _ _ ih | look _ _ ih =>
    have more := (step ok).2.2
    simp only [action,Int.add_zero] at more
    exact ih (Bool.and_eq_true_iff.mp syntaxOK).2 more
  | skip _ ih =>
    obtain ⟨opt,_,more⟩ := step ok
    rw [action,beq_iff_eq.mp (Bool.and_eq_true_iff.mp opt).1,Int.add_zero] at more
    exact ih (Bool.and_eq_true_iff.mp syntaxOK).2 more
  | take _ ih =>
    obtain ⟨opt,bound,more⟩ := step ok
    exact ih syntaxOK (Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp opt).2,decide_eq_true bound⟩,more⟩)
  | call mem _ sub _ _ ih next =>
    obtain ⟨syn,tail⟩ := Bool.and_eq_true_iff.mp syntaxOK
    obtain ⟨_,bound,more⟩ := step ok
    have left := ih (Bool.and_eq_true_iff.mp (syntax_rule syn mem)).1 (rule syn mem bound)
    rw [List.append_cancel_right sub.forest_span] at left
    exact left.append (next tail more)

theorem walk (d : Derives c env body (ts ++ rest) rest)
    (syntaxOK : body.all syntaxAtoms = true) (ok : check k body x y) :
    Walk k x y ts := by
  obtain ⟨d⟩ := d
  have h := derived d syntaxOK ok
  rwa [List.append_cancel_right d.forest_span] at h

end Ecma262.Grammar.Chart.Prefix.Levels
