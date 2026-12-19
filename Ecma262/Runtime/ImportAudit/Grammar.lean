module

public import Ecma262.Runtime.ImportAudit.Clauses

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ImportAudit
open Grammar
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem atomicClause (kind : nt = NT.ImportedDefaultBinding ∨
    nt = .NameSpaceImport ∨ nt = .ImportSpecifier) (rule : r ∈ productions cfg nt)
    (d : Derivation cfg (productions cfg) ρ r.rhs src rest) (span : Stream) :
    ∃ xs, Clause nt ⟨span,ρ,d.forest⟩ xs := by
  rcases kind with rfl|rfl|rfl
  · change r ∈ rulesImportedDefaultBinding at rule
    cases List.mem_singleton.mp rule
    cases d with
    | call sub _ body _ next =>
      cases next
      exact ⟨_,.defaultName (binding_ok sub body _)⟩
  · change r ∈ rulesNameSpaceImport at rule
    cases List.mem_singleton.mp rule
    cases d with
    | word _ d =>
      cases d with
      | word _ d =>
        cases d with
        | call sub _ body _ next =>
          cases next
          exact ⟨_,.namespaceObject (binding_ok sub body _)⟩
  · change r ∈ rulesImportSpecifier at rule
    simp [rulesImportSpecifier] at rule
    rcases rule with rfl|rfl
    · cases d with
      | call sub _ body _ next =>
        cases next
        exact ⟨_,.same (binding_ok sub body _)⟩
    · cases d with
      | call _ _ _ _ more =>
        cases more with
        | word _ d =>
          cases d with
          | call sub _ body _ next =>
            cases next
            refine ⟨_,.alias (name := ⟨_,_,_⟩) (binding_ok sub body _)⟩

private theorem importsList (rule : r ∈ productions cfg .ImportsList)
    (d : Derivation cfg (productions cfg) ρ atoms src rest)
    (eq : atoms = r.rhs) (span : Stream) :
    ∃ xs, Clause .ImportsList ⟨span,ρ,d.forest⟩ xs := by
  change r ∈ rulesImportsList at rule
  induction d generalizing r span
  all_goals simp only [rulesImportsList,List.mem_cons,List.not_mem_nil,or_false] at rule
  case call sub _ body _ next ih _ =>
    rcases rule with rfl | rfl <;> cases eq
    · cases next
      obtain ⟨_,spec⟩ := atomicClause (.inr (.inr rfl)) sub body _
      exact ⟨_,.first spec⟩
    · obtain ⟨_,prior⟩ := ih rfl _ sub
      cases next with
      | word _ more =>
        cases more with
        | call last _ node _ done =>
          cases done
          obtain ⟨_,spec⟩ := atomicClause (.inr (.inr rfl)) last node _
          exact ⟨_,.more prior spec⟩
  all_goals rcases rule with rfl | rfl <;> cases eq

private theorem group (kind : nt = NT.ImportedDefaultBinding ∨
    nt = .NameSpaceImport ∨ nt = .NamedImports) (rule : r ∈ productions cfg nt)
    (d : Derivation cfg (productions cfg) ρ r.rhs src rest) (span : Stream) :
    ∃ xs, Clause nt ⟨span,ρ,d.forest⟩ xs := by
  rcases kind with rfl|rfl|rfl
  · exact atomicClause (.inl rfl) rule d span
  · exact atomicClause (.inr (.inl rfl)) rule d span
  change r ∈ rulesNamedImports at rule
  simp [rulesNamedImports] at rule
  rcases rule with rfl|rfl
  · cases d with
    | word _ next =>
      cases next with
      | word _ done =>
        cases done
        exact ⟨_,.empty⟩
  · cases d with
    | word _ next =>
      cases next with
      | call ruleList _ sub _ more =>
        obtain ⟨_,list⟩ := importsList ruleList sub rfl _
        cases more with
        | skip endList =>
          cases endList with
          | word _ done =>
            cases done
            exact ⟨_,.names list⟩
        | take endList =>
          cases endList with
          | word _ last =>
            cases last with
            | word _ done =>
              cases done
              exact ⟨_,.trailing list⟩

theorem clause (rule : r ∈ productions cfg .ImportClause)
    (d : Derivation cfg (productions cfg) ρ r.rhs src rest) (span : Stream) :
    ∃ xs, Clause .ImportClause ⟨span,ρ,d.forest⟩ xs := by
  change r ∈ rulesImportClause at rule
  simp only [rulesImportClause,List.mem_cons,List.not_mem_nil,or_false] at rule
  rcases rule with rfl|rfl|rfl|rfl|rfl
  all_goals
    cases d with
    | call rule _ sub _ next =>
      obtain ⟨_,first⟩ := group (by simp) rule sub _
      cases next
      try exact ⟨_,.single (by simp) first⟩
      all_goals
        rename_i next
        cases next with
        | call last _ node _ done =>
          cases done
          obtain ⟨_,second⟩ := group (by simp) last node _
          exact ⟨_,.pair (by simp) first second⟩

end Ecma262.Runtime.ImportAudit
