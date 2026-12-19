module

public import Ecma262.Runtime.SourceAgreement.Localization.Reachable

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Reachable
open Grammar LexicalAudit Layouts SourceCode SourceRejection Residual Nesting

def cleared (c : Config) (n m d : Nat) (nt : NT) :=
  markerResolved c n m d nt || contextual nt || Holes.selected nt || Holes.enclosed nt ||
  Spread.selected nt || nt == .CoverParenthesizedExpressionAndArrowParameterList

theorem safe (yes : cleared c n m d nt = true) : Safe c n m d nt := by
  simp only [cleared,Bool.or_eq_true,beq_iff_eq] at yes
  rcases yes with ((((yes|yes)|yes)|yes)|yes)|rfl
  · exact markerSound yes
  · exact contextualSound yes
  · exact Holes.selectedSound yes
  · exact Holes.enclosedSound yes
  · exact Spread.sound yes
  · exact Spread.Cover.parenthesized _ _ _ _

def active (c : Config) (n m d : Nat) :=
  symbols.filter fun nt => !external nt && !separated (threshold nt) (rows c nt) &&
    !cleared c n m d nt

theorem available (syn : syntactic nt = true) (external' : external nt = false)
    (h : Diverges c w nt) (n m d : Nat) :
    nt ∈ active c n m d ∧ Conflict c n m d w nt := by
  obtain ⟨_,_,_,xs,ys,region,p,q,ne⟩ := h
  have cert : nt ∈ symbols := by
    apply List.mem_map.mpr
    refine ⟨nt.ctorIdx,?_,?_⟩
    · have bounds := of_decide_eq_true syn
      simp only [List.mem_range'_1];omega
    · cases nt <;> rfl
  have sep := Bool.eq_false_iff.mpr (fun yes => ne (Nesting.unique yes syn p q))
  have active' : cleared c n m d nt = false :=
    Bool.eq_false_iff.mpr fun yes => ne (equal_layout (safe yes) syn p q)
  refine ⟨List.mem_filter.mpr ⟨cert,by simp [external',sep,active']⟩,?_⟩
  obtain ⟨x,l,a⟩ := layout syn p
  obtain ⟨y,r,b⟩ := layout syn q
  have eq := p.span.trans q.span.symm
  refine ⟨_,_,_,_,_,region,p,q,_,l,_,r,a,b,?_⟩
  by_cases same : x = y
  · subst y
    have neq : xs.map width ≠ ys.map width := fun widths => ne ⟨a.tags.trans b.tags.symm,widths⟩
    exact .inr ⟨rfl,Bool.eq_false_iff.mpr (fun ok => neq (Enclosure.widths a b ok eq)),neq⟩
  · exact .inl ⟨same,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨conflict_of n a b eq,Categories.compatible a (p.children syn) b (q.children syn) eq m⟩,
      Comma.edge_agree a b eq true⟩,Comma.edge_agree a b eq false⟩⟩

/-- Select one direct disagreement once, independent of the finite
layout checks. In particular the ambiguous NativeFunction grammar
is excluded *before* any expansion bound is chosen. -/
theorem witness (h : Ambiguous entry f src) :
    ∃ gs original tokens marks,
      ASI.Lexed (entry.config f) entry.goal [] [] true [] gs src original marks ∧
      (∃ p : Parse (entry.config f) entry.goal [] tokens,
        ASI.Steps (entry.config f) entry.goal [] [] original tokens marks (ASI.roles .other p)) ∧
      ∃ nt, external nt = false ∧ Diverges (entry.config f) tokens nt ∧
        ∀ n m d, nt ∈ active (entry.config f) n m d ∧ Conflict (entry.config f) n m d tokens nt := by
  obtain ⟨_,_,_,_,lex,parse,_,syn,internal,bad⟩ := alternative h
  exact ⟨_,_,_,_,lex,parse,_,internal,bad,available syn internal bad⟩

theorem disagreement (h : ¬Agreement entry f src) :
    ∃ gs original tokens marks,
      ASI.Lexed (entry.config f) entry.goal [] [] true [] gs src original marks ∧
      (∃ p : Parse (entry.config f) entry.goal [] tokens,
        ASI.Steps (entry.config f) entry.goal [] [] original tokens marks (ASI.roles .other p)) ∧
      ∀ n m d, Located (entry.config f) n m d tokens (active (entry.config f) n m d) := by
  have amb := Classical.byContradiction (fun no => h (unambiguous no))
  obtain ⟨_,_,_,_,lex,parse,nt,_,_,all⟩ := witness amb
  exact ⟨_,_,_,_,lex,parse,fun n m d => ⟨nt,all n m d⟩⟩

end Ecma262.Runtime.SourceAgreement.Localization.Reachable
