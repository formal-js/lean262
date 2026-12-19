module

public import Ecma262.Runtime.StatementAudit.BindingPatterns.Values

@[expose] public section

namespace Ecma262.Runtime.StatementAudit.BindingPatterns
open Grammar ExpressionCoverage
open Bindings (Retained Row)
open SourceAgreement.Localization.Layouts (rows)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {c : Config} {ctx : Context} {row : List Atom} {xs : List Node}
    {ts : Grammar.Stream} {ρ : Env} {parts : List PatternPiece}

/-- Invert the generated row together with its child output constraints.
All options have been expanded by Layouts.rows. In particular an elision
may appear before the rest, or in place of the rest, independent of any
preceding elements. -/
theorem result {k : NT} (kind : k ∈ kinds) (mem : row ∈ rows c k)
    (h : Values row xs parts) : Result ctx k ts ρ xs parts := by
  simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    first
      | (change row ∈ [_] at mem
         simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
         rcases mem with rfl)
      | (change row ∈ [_,_] at mem
         simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
         rcases mem with rfl|rfl)
      | (change row ∈ [_,_,_] at mem
         simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
         rcases mem with rfl|rfl|rfl)
      | (change row ∈ [_,_,_,_,_] at mem
         simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
         rcases mem with rfl|rfl|rfl|rfl|rfl)
      | (change row ∈ [_,_,_,_,_,_,_,_,_] at mem
         simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
         rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  all_goals
    cases h
    repeat' first
      | (rename_i out rest; have check : Output _ _ _ := out; clear check; cases out; cases rest)
      | (rename_i rest; have check : Values _ _ _ := rest; clear check; cases rest)
    refine ⟨_,rfl,?_⟩
    first
      | apply Output.binding
      | apply Output.object
      | apply Output.array
      | apply Output.restProperty
      | apply Output.properties
      | apply Output.entries
      | apply Output.entry
      | apply Output.property
      | apply Output.element
      | apply Output.single
      | apply Output.restElement
    try simp only [IR.Pattern.names,IR.PatProperty.namesAll_eq,IR.PatEntry.namesAll_eq,
      IR.Target.namesOpt_eq,Option.toList,List.flatMap_nil,List.flatMap_cons,List.flatMap_append,
      List.append_nil,List.nil_append]
    first | rfl | assumption | (apply joined <;> assumption)

end Ecma262.Runtime.StatementAudit.BindingPatterns
