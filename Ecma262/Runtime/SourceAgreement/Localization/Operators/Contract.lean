module

public import Ecma262.Runtime.SourceAgreement.Localization.Operators.Tokens

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Operators
open Grammar Categories Nesting Layouts Chains

private def Descend (c : Config) (w : Bool) (xs : List Node) :=
  ∀ {child env ts rest sub}, Node.production child ts env sub ∈ xs →
    Licensed c child env ts rest sub → child ∈ audience → Aligned w child env →
      ∀ s : Cursor, s.level = 0 → starts child s.mode = true →
        Holds (levelOf child) s (scan w s ts) (endMode child)

private theorem Descend.tail (p : Descend c w (x :: xs)) : Descend c w xs :=
  fun m => p (List.mem_cons_of_mem _ m)

private theorem project (h : Fits c env slots xs) (sup : Supplied c xs rest)
    (s : Cursor) (ok : allows w nt s.level s.mode slots = true) (ctx : Aligned w nt env)
    (childOK : Descend c w xs) :
    Holds (levelOf nt) s (scan w s (xs.flatMap Node.span)) (endMode nt) := by
  induction h generalizing s rest with
  | done => exact ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2,by intros;rfl⟩
  | word t _ ih =>
    change Holds _ _ (scan w (advance w s t) _) _
    rw [allows] at ok
    split at ok
    · rename_i zero
      obtain ⟨low,tail⟩ := Bool.and_eq_true_iff.mp ok
      have step := physicalStep s w t zero (of_decide_eq_true low)
      refine step.trans (ih sup.tail _ ?_ childOK.tail)
      rw [step.finalMode]
      have value : (advance w s t).level = (stamp t).1 := by simp [advance,zero]
      rw [value]
      exact tail
    · rename_i nz
      have next : Holds (levelOf nt) s (advance w s t) s.mode :=
        ⟨by simp [advance,nz],by intros;simp [advance,nz]⟩
      refine next.trans (ih sup.tail _ ?_ childOK.tail)
      rw [next.finalMode]
      exact (Bool.and_eq_true_iff.mp ok).2
  | @token _ _ child _ t _ _ ih =>
    change Holds _ _ (scan w (advance w s t) _) _
    cases sup.head with
    | token cat parsed =>
      obtain ⟨value,k⟩ := tokenInfo cat parsed
      rw [allows] at ok
      split at ok
      · rename_i zero
        obtain ⟨pass,tail⟩ := Bool.and_eq_true_iff.mp ok
        have step := beq_iff_eq.mp (List.all_eq_true.mp pass _ k)
        have valid : levelOf nt ≤ 5 := by unfold levelOf;split <;> decide
        have bound := physicalStep s w t (k := levelOf nt) zero (by rw [step];exact valid)
        rw [step] at bound
        refine bound.trans (ih sup.tail _ ?_ childOK.tail)
        rw [bound.finalMode]
        have lvl : (advance w s t).level = (lexical child).1 := by simp [advance,zero,value]
        rw [lvl]
        exact tail
      · rename_i nz
        have next : Holds (levelOf nt) s (advance w s t) s.mode :=
          ⟨by simp [advance,nz],by intros;simp [advance,nz]⟩
        refine next.trans (ih sup.tail _ ?_ childOK.tail)
        rw [next.finalMode]
        have lvl : (advance w s t).level = s.level + (lexical child).1 := by simp [advance,value]
        rw [lvl]
        exact (Bool.and_eq_true_iff.mp ok).2
  | @call child _ ts _ _ _ _ syn lic _ ih =>
    rw [List.flatMap_cons,Node.span,append]
    rw [allows] at ok
    split at ok
    · rename_i zero
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨m,entry⟩,pass⟩,low⟩,tail⟩ := ok
      have member := List.contains_iff_mem.mp m
      have piece := childOK (.head _) lic member (extendsContext ctx pass) s zero entry
      refine (piece.reduce low).trans (ih sup.tail _ ?_ childOK.tail)
      rw [level,piece.finalMode,zero,(summary lic syn).balance,(active member).2,Int.zero_add]
      exact tail
    · obtain ⟨above,tail⟩ := Bool.and_eq_true_iff.mp ok
      have piece := hidden (k := levelOf nt) w (of_decide_eq_true above)
        (Enclosure.nonnegative syn lic)
      refine piece.trans (ih sup.tail _ ?_ childOK.tail)
      rw [level,piece.finalMode,(summary lic syn).balance]
      exact tail

theorem contract (p : Licensed c nt env ts rest xs) (m : nt ∈ audience)
    (ctx : Aligned w nt env) (s : Cursor) (zero : s.level = 0) (start : starts nt s.mode) :
    Holds (levelOf nt) s (scan w s ts) (endMode nt) := by
  by_cases ident : nt = .Identifier
  · subst nt
    exact name p w s zero
  obtain ⟨_,h,ok⟩ := rowCheck p m ctx start ident
  rw [←p.span]
  apply project h (p.children (active m).1) s (by rwa [zero]) ctx
  intro child env part suffix sub member lic inside pass init base entry
  exact contract lic inside pass init base entry
termination_by sizeOf xs
decreasing_by
  have smaller := List.sizeOf_lt_of_mem member
  simp only [Node.production.sizeOf_spec] at smaller
  omega

end Ecma262.Runtime.SourceAgreement.Localization.Operators
