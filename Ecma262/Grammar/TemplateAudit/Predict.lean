module

public import Ecma262.Grammar.TemplateAudit.Append

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TemplateAudit
open Runtime.SourceAgreement.Localization
open Lexical Numerals Quoted
open StringNumeric (point tokens Base)
open Template

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {c : Config} {k : NT} {ds rest : List Nat} {xs : List Node}

/-- Neither type of delimiter can be the start of a TemplateCharacter.
A single dollar sign requires the lookahead that distinguishes ${. -/
private theorem stop (kind : Kind) (h : Character ds rest v) (tail : List Nat) :
    ds ++ rest ≠ kind.last ++ tail := by
  cases h with
  | dollar no =>
    cases kind <;> simp [Kind.last]
    all_goals rintro rfl; exact no rfl
  | escaped | invalid | continuation => cases kind <;> simp [Kind.last]
  | newline b => cases b <;> cases kind <;> simp [Kind.last]
  | ordinary no =>
    intro eq
    cases kind <;> simp [Kind.last] at eq <;> exact no (by simp [eq.1])

private theorem compare_seq {a b s t : List Nat} {ys : List Node} {u v : Option Units}
    {l r : Kind}
    (left : Sequence c a (l.last ++ s) xs v) (right : Sequence c b (r.last ++ t) ys u)
    (eq : a ++ (l.last ++ s) = b ++ (r.last ++ t)) :
    a = b ∧ xs = ys ∧ v = u := by
  generalize hl : l.last ++ s = p at left eq
  induction left generalizing b ys u with
  | empty =>
    cases right with
    | empty => exact ⟨rfl,rfl,rfl⟩
    | cons _ head _ _ =>
      rw [List.append_assoc] at eq
      exact (stop l head s (eq.symm.trans hl.symm)).elim
  | @cons a b rem children v tail w read head value more ih =>
    rw [List.append_assoc] at eq
    cases right with
    | empty => exact (stop r head t eq).elim
    | @cons a' b' rem' children' v' tail' w' read' head' value' more' =>
      rw [List.append_assoc] at eq
      obtain ⟨rfl,rfl⟩ := templatePredict c read read' eq
      have same := value.cooked.symm.trans value'.cooked
      obtain ⟨rfl,rfl,rfl⟩ := ih more' hl (List.append_cancel_left eq)
      subst v'
      exact ⟨rfl,rfl,rfl⟩

/-- The prefix determines both its end and its alternative. No assumption
about the ending position is needed. Escapes, invalid escapes, and CRLF
participate via the suffix-sensitive TemplateCharacter prediction rule. -/
theorem predict {l r : Kind} {a b s t : List Nat} {ys : List Node}
    (left : Hit c l.nt a s xs) (right : Hit c r.nt b t ys)
    (eq : a ++ s = b ++ t) :
    l = r ∧ a = b ∧ s = t ∧ xs = ys := by
  obtain ⟨u,cs,v,rfl,rfl,x,_⟩ := component left
  obtain ⟨w,ks,z,rfl,rfl,y,_⟩ := component right
  simp only [List.cons_append,List.cons.injEq,List.append_assoc] at eq
  obtain ⟨rfl,rfl,rfl⟩ := compare_seq x y eq.2
  have last := List.append_cancel_left eq.2
  have first := eq.1
  cases l <;> cases r <;> simp [Kind.first,Kind.last] at first last ⊢ <;> assumption

end Ecma262.Grammar.TemplateAudit
