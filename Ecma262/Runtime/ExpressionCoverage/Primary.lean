module

public import Ecma262.Runtime.ExpressionCoverage.Primary.Compiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Primary
open Grammar

variable {ctx : Context} {x : Node} {k : NT}

private theorem direct_cases (m : k ∈ direct) :
    k = .IdentifierReference ∨ k = .Literal ∨ k ∈ childKinds := by
  simp only [direct,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem typed (p : Input ctx k x) (m : k ∈ kinds) (children : Ready ctx x) : Typed ctx x := by
  simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · obtain ⟨_,_,_,rfl,h⟩ := head p
    cases h with
    | thisWord w => exact fun _ _ => ⟨_,this_program w,rfl,rfl,rfl⟩
    | regexp => exact fun _ _ => ⟨_,regexp_program _ _,rfl,rfl,rfl⟩
    | operand kind generated _ =>
      have input := input_child p (by decide) (.head _) generated
      apply operand kind
      rcases direct_cases kind with rfl|rfl|other
      · exact Atoms.identifier input
      · exact Atoms.literal input
      · exact children _ (.head _) _ other input
  · obtain ⟨_,_,_,_,_,_,_,rfl,l,r,sub⟩ := group p
    exact parentheses l r (children _ (.tail _ (.head _)) _ (by decide) sub)

end Ecma262.Runtime.ExpressionCoverage.Primary
