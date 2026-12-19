module

public import Ecma262.Grammar.LexicalAudit

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.Delimiter
open Grammar LexicalAudit ASI

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

/-- A parameter list ends immediately before the closing parenthesis.
A body ends before the closing brace. The delimiter can carry trivia,
including a line terminator, and the rest of the source is unrestricted. -/
def Closing (t : Token) :=
  t.text.map Fin.val = [41] ∨ t.text.map Fin.val = [125]

def safeLook : List Look → Bool
  | [] => true
  | .noLT :: more => !more.isEmpty && safeLook more
  | .word ws :: more => (!ws.contains [41] && !ws.contains [125]) && safeLook more

def safe : Atom → Bool
  | .call k _ => syntactic k
  | .look _ alts => alts.all safeLook
  | .opt a => safe a
  | .word _ | .token .. | .noLT => true
  | _ => false

def certificate (c : Config) :=
  (List.range' NT.IdentifierReference.ctorIdx
    (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx)).all fun i =>
      (productions c (NT.ofNat i)).all fun r => r.rhs.all safe

theorem checked (c : Config) : certificate c = true := by
  cases c with
  | mk annex _ strict _ _ _ => cases annex <;> cases strict <;> rfl

theorem rule {c : Config} {nt : NT} {r : Rule} (syn : syntactic nt = true)
    (mem : r ∈ productions c nt) : r.rhs.all safe = true := by
  have all := checked c
  unfold certificate at all
  have index : nt.ctorIdx ∈ List.range' NT.IdentifierReference.ctorIdx
      (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx) := by
    have bounds := of_decide_eq_true syn
    simp only [List.mem_range'_1]
    omega
  have rows := List.all_eq_true.mp all _ index
  rw [Ecma262.Grammar.NT.ofNat_ctorIdx] at rows
  exact List.all_eq_true.mp rows _ mem

variable {t : Token} {look : List Look}

private theorem edge (ok : safeLook look) (close : Closing t) (xs : Grammar.Stream) :
    ahead look [] = look.isEmpty ∧ ahead look (t :: xs) = look.isEmpty := by
  induction look with
  | nil => exact ⟨rfl,rfl⟩
  | cons a more ih =>
    cases a with
    | noLT =>
      obtain ⟨ne,rest⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨h,k⟩ := ih rest
      rw [Bool.not_eq_true'] at ne
      simp [ahead,h,k,ne]
    | word ws =>
      have both := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1
      simp only [Bool.not_eq_true'] at both
      refine ⟨rfl,?_⟩
      rcases close with word|word
      · simp only [ahead,word,both.1,Bool.false_and]; rfl
      · simp only [ahead,word,both.2,Bool.false_and]; rfl

theorem ahead_drop (ok : safeLook look) (close : Closing t) (xs ys : Grammar.Stream) :
    ahead look (xs ++ t :: ys) = ahead look xs := by
  induction look generalizing xs with
  | nil => rfl
  | cons a more ih =>
    cases xs with
    | nil => exact (edge ok close ys).2.trans (edge ok close ys).1.symm
    | cons x xs =>
      cases a with
      | noLT =>
        rw [ahead,ahead,ih (Bool.and_eq_true_iff.mp ok).2]; rfl
      | word => simp only [List.cons_append,ahead,ih (Bool.and_eq_true_iff.mp ok).2]

theorem any_ahead_extend {t : Token} {alts : List (List Look)} (ok : alts.all safeLook)
    (close : Closing t) (xs tail : Grammar.Stream) :
    alts.any (fun a => ahead a (xs ++ t :: tail)) = alts.any (fun a => ahead a xs) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  apply exists_congr
  intro a
  exact and_congr_right fun mem => by rw [ahead_drop (List.all_eq_true.mp ok a mem) close]

end Ecma262.Runtime.DynamicEarlyAudit.Delimiter
