module

public import Ecma262.Runtime.SourceAgreement.Localization.Operators.Verify

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Operators
open Grammar Categories Nesting Layouts Chains LexicalDeterminism

theorem label (cat : TokenCategory nt) (p : Parse c nt [] (input t.text)) :
    identify (spellingOf t) ∈ possibilities nt := by
  have seen : kind (spellingOf t) ∈ possibilities nt := Categories.member cat p
  unfold identify
  split
  · rename_i word
    by_cases lit : nt = .RegularExpressionLiteral
    · subst nt
      obtain ⟨_,_,h⟩ := literal_total t p
      have spells := (literal_iff t p _ _).mp h
      rcases word with e|e|e <;>
        exact (word_excluded (t := t) (text := _) (by decide) e spells).elim
    by_cases num : nt = .NumericLiteral
    · subst nt
      have h := Spread.digitRequired p
      unfold spellingOf at word
      rcases word with e|e|e <;> rw [e] at h <;> contradiction
    simp only [TokenCategory,List.mem_cons,List.not_mem_nil,or_false] at cat
    rcases word with e|e|e <;> rw [e] at seen <;>
      rcases cat with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | contradiction | exact (by decide) seen
  · exact seen

theorem tokenInfo (cat : TokenCategory nt) (p : Parse c nt [] (input t.text)) :
    (stamp t).1 = (lexical nt).1 ∧ identify (spellingOf t) ∈ possibilities nt := by
  have good : LexicalAudit.syntaxAtoms (.token nt []) = true := by
    simp only [TokenCategory,List.mem_cons,List.not_mem_nil,or_false] at cat
    rcases cat with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact ⟨congrArg Prod.fst (lexical_sound good p),label cat p⟩

theorem physicalStep (s : Cursor) (w : Bool) (t : Token) (level0 : s.level = 0)
    (low : k ≤ (action w s.mode (identify (spellingOf t))).2) :
    Holds k s (advance w s t) (action w s.mode (identify (spellingOf t))).1 := by
  refine ⟨by simp [advance,level0],fun n le => ?_⟩
  have no := Nat.not_lt.mpr (Nat.le_trans le low)
  simp [advance,no]

theorem name (p : Licensed c .Identifier env ts rest xs)
    (w : Bool) (s : Cursor) (level0 : s.level = 0) :
    Holds 5 s (scan w s ts) .complete := by
  obtain ⟨t,rfl,e⟩ := Categories.identifier p
  have found : identify (spellingOf t) = .ordinary := by
    change kind (spellingOf t) = .ordinary at e
    unfold identify
    split
    · rename_i word
      rcases word with h|h|h <;> rw [h] at e <;> contradiction
    · exact e
  have ok : action w s.mode (identify (spellingOf t)) = (.complete,5) := by
    rw [found];cases s.mode <;> rfl
  have hit := physicalStep s w t (k := 5) level0 (by rw [ok];exact Nat.le_refl _)
  rw [ok] at hit
  exact hit

end Ecma262.Runtime.SourceAgreement.Localization.Operators
