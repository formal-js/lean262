module

public import Ecma262.Runtime.ExpressionCoverage.Operands
public import Ecma262.Runtime.ExpressionCoverage.Member

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage
open Grammar

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {x : Node} {k : NT}

theorem Smaller.parens (ih : Smaller ctx x) (p : Input ctx .ParenthesizedExpression x) :
    Primary.Ready ctx x := by
  obtain ⟨_,_,_,_,_,_,_,rfl,_⟩ := Primary.group p
  intro y mem j _ sub
  obtain ⟨_,_,_,rfl⟩ := sub.shape
  have solved := ih _ (child mem)
  simp only [Node.children,List.mem_cons,List.not_mem_nil,or_false,
    Node.production.injEq,reduceCtorEq,false_or,or_false] at mem
  obtain ⟨rfl,_,_,_⟩ := mem
  exact solved.get (by decide) sub

theorem Smaller.reference (ih : Smaller ctx x) (p : Input ctx k x) (m : k ∈ references) :
    Typed ctx x := by
  simp only [references,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with (((left|call)|member)|primary)|(rfl|rfl)
  · exact Left.typed p left ih.optional
  · exact Calls.typed p call ih.call
  · exact Member.typed p member ih.member
  · simp only [Primary.kinds,List.mem_cons,List.not_mem_nil,or_false] at primary
    rcases primary with rfl|rfl
    · exact Primary.typed p (by decide) (ih.primary p)
    · exact Primary.typed p (by decide) (ih.parens p)
  · exact Atoms.identifier p
  · exact Atoms.literal p

/-- This part of the step requires no assumption about sibling
evaluation order. Each obligation concerns a strict subtree. -/
theorem Smaller.core (ih : Smaller ctx x) (m : k ∈ categories) (p : Input ctx k x)
    (rest : k ∈ pending → Typed ctx x) : Binary.Output ctx k x := by
  simp only [categories,List.mem_append] at m
  rcases m with (op|ref)|more
  · exact ih.operator_output p op
  · exact (ih.reference p ref).output
  · exact (rest more).output

/-- Structural induction applies to lexical leaves too, and respects
the replacement tree for every supplemental grammar. -/
theorem close (x : Node) (step : ∀ y, Within x y → Smaller ctx y → Solved ctx y) :
    Solved ctx x := by
  apply step x (.self _)
  intro y below
  exact close y (fun z loc => step z (below.position.trans loc))
termination_by sizeOf x
decreasing_by exact below.smaller

end Ecma262.Runtime.ExpressionCoverage
