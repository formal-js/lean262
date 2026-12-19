module

public import Ecma262.Runtime.ExpressionCoverage.Patterns.Leaves

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Patterns
open Grammar ScriptSyntax

set_option maxRecDepth 12288
set_option maxHeartbeats 2200000

variable {ctx : Context} {x : Node} {k : NT}

theorem result_pattern (out : ∀ path, Result ctx .AssignmentPattern x path) :
    Assignment.Pattern ctx x := by
  intro path
  obtain ⟨_,code,shape⟩ := out path
  cases shape
  exact ⟨_,code⟩

private theorem step (p : Input ctx k x) (m : k ∈ levels) (ih : Ready ctx x)
    (next : Next ctx x) (nested : Nested ctx x) (path : List Nat) : Result ctx k x path := by
  simp only [levels,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with known|rfl|rfl|rfl|rfl|rfl
  · exact join p known next path
  · obtain ⟨e,h⟩ := initializer p ih path
    exact ⟨.part (.expression e),h,.init⟩
  · obtain ⟨_,_,_,rfl⟩ := p.shape
    obtain ⟨n,gap⟩ := Arrays.elision p
    exact ⟨.part (.literal (.elision (n+1))),gap.translate path,.gap⟩
  · obtain ⟨t,h,_⟩ := target p ih nested path
    exact ⟨.target t,h,.target⟩
  · exact property p ih next path
  · obtain ⟨e,h⟩ := rest_property p ih nested path
    exact ⟨.rest (Destructuring.expressionTarget e),h,.restProperty⟩

/-- Nested supplemental patterns are compiled by structural descent
within the *refined* tree. Calls back into expression coverage occur
only at a LeftHandSideExpression or AssignmentExpression operand. -/
theorem result {x : Node} {k : NT} (p : Input ctx k x) (m : k ∈ levels) (ih : Ready ctx x)
    (path : List Nat) : Result ctx k x path := by
  have recurs (y : Node) (pos : Below x y) (j : NT) (member : j ∈ levels)
      (sub : Input ctx j y) (site : List Nat) : Result ctx j y site :=
    result sub member (fun z under => ih z (pos.position.below under)) site
  exact step p m ih (fun y mem => recurs y (child mem))
    (fun y pos sub => result_pattern (recurs y pos _ (by decide) sub)) path
termination_by sizeOf x
decreasing_by exact pos.smaller

theorem of_ready (p : Input ctx .AssignmentPattern x) (ready : Ready ctx x) :
    Assignment.Pattern ctx x :=
  result_pattern (result p (by decide) ready)

theorem pattern (p : Input ctx .AssignmentPattern x) (ih : Smaller ctx x) :
    Assignment.Pattern ctx x := by
  apply of_ready p
  intro y pos k m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl <;> exact (ih y pos).get (by decide)

end Ecma262.Runtime.ExpressionCoverage.Patterns
