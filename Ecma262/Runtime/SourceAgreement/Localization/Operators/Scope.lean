module

public import Ecma262.Runtime.SourceAgreement.Localization.Operators.Select

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Operators.Select
open Grammar Layouts Residual SourceRejection SourceCode

def remaining : List NT := [
  .Statement,.StatementList,.StatementListItem,.AwaitUsingDeclaration,.IfStatement,.IterationStatement,.ForStatement,.ForInOfStatement,.CaseBlock,.CaseClauses,.CaseClause,.ClassElementList,.ModuleItemList,.ModuleItem,.ExportDeclaration]

set_option smartUnfolding false in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem generated (c : Config) : active c 2 2 2 = remaining := by
  cases c with
  | mk annex _ strict _ _ _ =>
    cases annex
    · rfl
    cases strict <;> rfl


private theorem keep {ls : List NT} {site : NT → Bool} (bad : Conflict c 2 2 2 w nt)
    (yes : nt ∈ ls) (ok : site nt → Safe c 2 2 2 nt) :
    nt ∈ ls.filter (fun key => !site key) := by
  apply List.mem_filter.mpr
  exact ⟨yes,(Bool.not_eq_true' _).mpr (Bool.eq_false_iff.mpr (fun h => ok h _ bad))⟩

theorem includeSite (syn : LexicalAudit.syntactic nt)
    (internal : Reachable.external nt = false) (bad : Reachable.Diverges c w nt) :
    nt ∈ remaining := by
  obtain ⟨m,e⟩ := Reachable.available syn internal bad 2 2 2
  rw [←generated c]
  exact keep e (keep e (keep e (keep e (keep e (keep e
    (keep e m Counter.selectedSound) Paths.selectedSound)
    Sections.selectedSound) Prefixes.selectedSound) Chains.selectedSound)
    Arithmetic.selectedSound) selectedSound

/-- The same list suffices for every configuration, including both
forms of the Annex B conditional productions. -/
theorem scope (h : Ambiguous entry f src) :
    ∃ gs original tokens marks,
      ASI.Lexed (entry.config f) entry.goal [] [] true [] gs src original marks ∧
      (∃ p : Parse (entry.config f) entry.goal [] tokens,
        ASI.Steps (entry.config f) entry.goal [] [] original tokens marks (ASI.roles .other p)) ∧
      ∃ nt ∈ remaining, Reachable.Diverges (entry.config f) tokens nt := by
  obtain ⟨_,_,_,_,lex,parse,_,syn,internal,bad⟩ := Reachable.alternative h
  exact ⟨_,_,_,_,lex,parse,_,includeSite syn internal bad,bad⟩

theorem sufficient {entry : Entry} {marks : List Bool} (rule : ∀ nt ∈ remaining, ¬ Reachable.Diverges (entry.config f) tokens nt)
    (lexed : ASI.Lexed (entry.config f) entry.goal [] [] true [] gs src original marks)
    (parse : Parse (entry.config f) entry.goal [] tokens)
    (steps : ASI.Steps (entry.config f) entry.goal [] [] original tokens marks (ASI.roles .other parse)) :
    Agreement entry f src := by
  apply unambiguous
  intro bad
  obtain ⟨_,_,_,_,lex,⟨other,more⟩,nt,mem,same⟩ := scope bad
  have syn : LexicalAudit.syntactic entry.goal = true := by cases entry <;> rfl
  obtain ⟨_,_,_,_,eq⟩ := LexicalDeterminism.unique_streams syn lexed lex parse other steps more
  cases eq
  exact rule nt mem same



theorem fixedLayout (syn : LexicalAudit.syntactic nt) (internal : Reachable.external nt = false)
    (done : nt ∉ remaining) (p : Licensed c nt env ts rest xs)
    (q : Licensed c nt env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width := by
  apply Classical.byContradiction
  intro diff
  have region : Interval (ts ++ rest) (ts ++ rest) := ⟨[],[],by simp⟩
  exact done (includeSite syn internal ⟨_,_,_,_,_,region,p,q,diff⟩)

/-- Every immediate split in the expression grammar is determined by
the token span, right context and grammar parameters. Its descendants
may still include statement lists inside functions or class elements. -/
theorem expressions (lo : NT.IdentifierReference.ctorIdx ≤ nt.ctorIdx)
    (hi : nt.ctorIdx ≤ NT.Expression.ctorIdx) (p : Licensed c nt env ts rest xs)
    (q : Licensed c nt env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width := by
  apply fixedLayout _ _ _ p q
  · exact decide_eq_true ⟨lo,Nat.le_trans hi (by decide)⟩
  · unfold Reachable.external
    split
    · exact (show ¬ NT.NativeFunction.ctorIdx ≤ NT.Expression.ctorIdx by decide) hi |>.elim
    · exact (show ¬ NT.NativeFunctionAccessor.ctorIdx ≤ NT.Expression.ctorIdx by decide) hi |>.elim
    · rfl
  · intro m
    have yes : remaining.all (fun sym => decide (NT.Expression.ctorIdx < sym.ctorIdx)) = true := rfl
    exact (Nat.not_lt_of_ge hi) (of_decide_eq_true (List.all_eq_true.mp yes _ m))

end Ecma262.Runtime.SourceAgreement.Localization.Operators.Select
