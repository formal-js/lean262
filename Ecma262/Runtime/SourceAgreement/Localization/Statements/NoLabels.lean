module

public import Ecma262.Runtime.SourceAgreement.Localization.Statements.Switch

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Statements.Switch
open Grammar Layouts Nesting Categories Chains

theorem pass (s : Cursor) (t : Token) (zero : s.level = 0)
    (ok : safe s.prev (Operators.identify (spellingOf t))) :
    Holds s (advance s t) (dot (Operators.identify (spellingOf t))) := by
  refine ⟨by simp [advance,zero],?_⟩
  rcases Bool.or_eq_true_iff.mp ok with p|p
  · simp [advance,p]
  · have no := Option.isNone_iff_eq_none.mp p
    simp [advance,no]

theorem name (p : Licensed c .Identifier env ts rest xs) (s : Cursor) (zero : s.level = 0) :
    Holds s (scan s ts) false := by
  obtain ⟨t,rfl,e⟩ := Categories.identifier p
  have found : Operators.identify (spellingOf t) = .ordinary := by
    change kind (spellingOf t) = .ordinary at e
    unfold Operators.identify
    split
    · rename_i word
      rcases word with h|h|h <;> rw [h] at e <;> contradiction
    · exact e
  have h := pass s t zero (by simp [found,safe,label])
  rw [found] at h
  exact h

private def Descend (c : Config) (xs : List Node) :=
  ∀ {child env ts rest sub}, Node.production child ts env sub ∈ xs →
    Licensed c child env ts rest sub → LexicalAudit.syntactic child → allowed child →
      ∀ s : Cursor, s.level = 0 → fromDot child s.prev = true →
        Holds s (scan s ts) false

private theorem Descend.tail (p : Descend c (x :: xs)) : Descend c xs :=
  fun m => p (List.mem_cons_of_mem _ m)

private theorem project (h : Fits c env slots xs) (sup : Supplied c xs rest)
    (s : Cursor) (ok : allows s.level s.prev slots = true) (childOK : Descend c xs) :
    Holds s (scan s (xs.flatMap Node.span)) false := by
  induction h generalizing s rest with
  | done => exact ⟨(Bool.not_eq_true' _).mp (Bool.and_eq_true_iff.mp ok).2,rfl⟩
  | word t _ ih =>
    change Holds _ (scan (advance s t) _) _
    rw [allows] at ok
    split at ok
    · rename_i zero
      obtain ⟨allowed,tail⟩ := Bool.and_eq_true_iff.mp ok
      have step := pass s t zero allowed
      refine step.trans (ih sup.tail _ ?_ childOK.tail)
      rw [step.1]
      have value : (advance s t).level = (stamp t).1 := by simp [advance,zero]
      rw [value]
      exact tail
    · rename_i nz
      have step : Holds s (advance s t) s.prev := by simp [Holds,advance,nz]
      refine step.trans (ih sup.tail _ ?_ childOK.tail)
      rw [step.1]
      exact (Bool.and_eq_true_iff.mp ok).2
  | @token _ _ child _ t _ _ ih =>
    change Holds _ (scan (advance s t) _) _
    cases sup.head with
    | token cat parsed =>
      obtain ⟨value,k⟩ := Operators.tokenInfo cat parsed
      rw [allows] at ok
      split at ok
      · rename_i zero
        obtain ⟨valid,tail⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨allowed,plain⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid _ k)
        have step := pass s t zero allowed
        refine step.trans (ih sup.tail _ ?_ childOK.tail)
        rw [step.1,(Bool.not_eq_true' _).mp plain]
        have lvl : (advance s t).level = (lexical child).1 := by simp [advance,zero,value]
        rw [lvl]
        exact tail
      · rename_i nz
        have step : Holds s (advance s t) s.prev := by simp [Holds,advance,nz]
        refine step.trans (ih sup.tail _ ?_ childOK.tail)
        rw [step.1]
        have lvl : (advance s t).level = s.level + (lexical child).1 := by simp [advance,value]
        rw [lvl]
        exact (Bool.and_eq_true_iff.mp ok).2
  | @call child _ ts _ _ _ _ syn lic _ ih =>
    rw [List.flatMap_cons,Node.span,append]
    rw [allows] at ok
    split at ok
    · rename_i zero
      obtain ⟨both,tail⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨m,start⟩ := Bool.and_eq_true_iff.mp both
      have piece := childOK (.head _) lic syn m s zero start
      refine piece.trans (ih sup.tail _ ?_ childOK.tail)
      rw [level,piece.1,zero,(summary lic syn).balance,(checked (c := c) syn m (prev := s.prev) start).1,Int.zero_add]
      exact tail
    · obtain ⟨above,tail⟩ := Bool.and_eq_true_iff.mp ok
      have piece := hidden (s := s) (of_decide_eq_true above) (Enclosure.nonnegative syn lic)
      refine piece.trans (ih sup.tail _ ?_ childOK.tail)
      rw [level,piece.1,(summary lic syn).balance]
      exact tail

/-- No visible case or default label can occur in the expression
or statement list of a switch clause, including nested switches.
The finite check also covers Annex B productions. -/
theorem noLabels (p : Licensed c nt env ts rest xs) (syn : LexicalAudit.syntactic nt)
    (yes : allowed nt) (s : Cursor) (zero : s.level = 0) (start : fromDot nt s.prev) :
    Holds s (scan s ts) false := by
  rcases (checked (c := c) syn yes start).2 with eq|valid
  · subst nt
    exact name p s zero
  obtain ⟨_,m,h⟩ := layout syn p
  rw [←p.span]
  apply project h (p.children syn) s (by rw [zero];exact List.all_eq_true.mp valid _ m)
  intro child env part suffix sub member lic inside pass init base entry
  exact noLabels lic inside pass init base entry
termination_by sizeOf xs
decreasing_by
  have smaller := List.sizeOf_lt_of_mem member
  simp only [Node.production.sizeOf_spec] at smaller
  omega

end Ecma262.Runtime.SourceAgreement.Localization.Statements.Switch
