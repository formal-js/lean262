module

public import Ecma262.Runtime.Core

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime
open Grammar

variable {cfg : Config} {goal : NT} {args : List Argument} {source : Source}
    {tree : Node} {δ : Dispatch} {h : Heap}

private def ParseEvidence : {α : Type} → Command α → Outcome α → Prop
  | _, .parse c g a src, .ok (some t) => ASI.RefinedText c g a src t
  | _, .parse c g a src, .ok none => ParseFailure c g a src ∨ SupplementalFailure c g a src
  | _, .parse .., .error _ => False
  | _, _, _ => True

private theorem evidence {cmd : Command α} (step : Executes δ h cmd h' out) :
    ParseEvidence cmd out := by
  cases step <;> try exact True.intro
  case parse p => exact p
  case rejected p => exact Or.inl (ParseFailure.of_cannotParse p)
  case supplementalRejected p => exact Or.inr p
  case parseFailure p => exact Or.inl p

/-- This is the syntax stage. Static semantic checks and translation come
later, and a gap in either cannot serve as a parse failure certificate. -/
theorem parsed_iff :
    Executes δ h (.parse cfg goal args source) h (.ok (some tree)) ↔
      ASI.RefinedText cfg goal args source tree := by
  constructor
  · exact fun step => evidence step
  · exact Executes.parse

theorem rejection_iff :
    Executes δ h (.parse cfg goal args source) h (.ok none) ↔
      ¬ ∃ tree, ASI.RefinedText cfg goal args source tree := by
  rw [← rejection_iff_no_refined_tree]
  constructor
  · exact fun step => evidence step
  · rintro (p | p)
    · exact .parseFailure p
    · exact .supplementalRejected p

theorem parse_syntax_total (δ : Dispatch) (h : Heap) (cfg : Config) (goal : NT)
    (args : List Argument) (source : Source) :
    ∃ result, Executes δ h (.parse cfg goal args source) h (.ok result) := by
  by_cases yes : ∃ tree, ASI.RefinedText cfg goal args source tree
  · obtain ⟨tree,accepted⟩ := yes
    exact ⟨_,.parse accepted⟩
  · exact ⟨none,rejection_iff.mpr yes⟩

theorem parse_exclusive (yes : Executes δ h (.parse cfg goal args source) h (.ok (some tree)))
    (no : Executes δ h (.parse cfg goal args source) h (.ok none)) : False :=
  rejection_iff.mp no ⟨_,parsed_iff.mp yes⟩

end Ecma262.Runtime
