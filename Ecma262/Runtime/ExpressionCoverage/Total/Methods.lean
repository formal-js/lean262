module

public import Ecma262.Runtime.ExpressionCoverage.Total.Site
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Methods.Scope

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total
open Grammar FunctionLists
open MethodDefinitionAudit (Definition Parts)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {ts : Stream} {ρ : Env} {xs : List Node}
    {k : MethodDefinitionAudit.Kind} {x core : Node} {p : Parts}

/-- The body is a proper descendant for all six grammar rows. Async
and generator methods pass through the intermediate method production. -/
theorem methodBelow (d : Definition k x core p) : Below x (p.code k) := by
  have here : Within x core := by
    cases d
    · exact .self _
    · exact ⟨[0],rfl⟩
  exact here.child (ObjectMethods.Returns.member d.layout)

private theorem check_eq (d : Definition k x core p) :
    Nested.memberCheck x = body Nested.itemTag (p.code k) := by
  cases d <;> rename_i nest layout <;> cases layout <;> first | contradiction | rfl

theorem methodCheck (site : Nested.Site ctx (.production .MethodDefinition ts ρ xs)) :
    Nested.memberCheck (.production .MethodDefinition ts ρ xs) = true := by
  obtain ⟨_,retained⟩ := generated site
  obtain ⟨kind,_,_,d,_⟩ := Objects.method_form retained
  rw [check_eq d]
  have tag : kind.bodyTag ∈ FunctionBody.kinds := by cases kind <;> decide
  exact headerBody (site.down (methodBelow d).position) tag

/-- Only statement list items in the method's own body are needed.
Check nesting afresh at the function boundary, independently of loops
or switches enclosing the definition. -/
theorem methodBody (site : Nested.Site ctx (.production .MethodDefinition ts ρ xs))
    (given : ∀ {us σ ys},
      Below (.production .MethodDefinition ts ρ xs) (.production .StatementListItem us σ ys) →
      Labels.inspect .nesting (.production .StatementListItem us σ ys) {} = false →
      Nested.accepts (.production .StatementListItem us σ ys) = true) :
    FunctionLists.methodBody (.production .MethodDefinition ts ρ xs) = true := by
  obtain ⟨_,retained⟩ := generated site
  obtain ⟨kind,_,_,d,_⟩ := Objects.method_form retained
  have tag : kind.bodyTag ∈ FunctionBody.kinds := by cases kind <;> decide
  have loc := methodBelow d
  have code := site.down loc.position
  obtain ⟨_,pass⟩ := generated code
  apply (methodBody_iff d).mpr
  apply bodyShape pass tag (nesting code tag)
  intro us σ ys pos _
  exact given ⟨loc.position.trans pos,Nat.lt_of_le_of_lt pos.le loc.smaller⟩

end Ecma262.Runtime.ExpressionCoverage.Total
