module

public import Ecma262.Runtime.ExpressionCoverage.Weak.Methods

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.ParameterOperands
open Grammar SourceCode StrictMode MethodDefinitionAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {ctx : Context} {x core : Node} {k : MethodDefinitionAudit.Kind} {p : Parts}

/-- Only inspect the method body. The parameter grammar places its own
restrictions on destructuring, rest and default initializers. -/
def methodBody (x : Node) : Bool :=
  x.symbol == some .MethodDefinition &&
    (Grammar.Classes.definition x).children.reverse[1]?.any FunctionBody.simple

theorem methodBody_iff (d : Definition k x core p) :
    methodBody x = true ↔ FunctionBody.simple (p.code k) = true := by
  cases d <;> rename_i nesting layout <;> cases layout <;> first | contradiction | rfl

theorem methodBody_extend (yes : ObjectMethods.Returns.plain x = true) : methodBody x = true := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp yes
  exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp a).1,b⟩

private theorem core_valid (origin : Input ctx .MethodDefinition x)
    (d : Definition k x core p) : Valid ctx core := by
  cases d with
  | direct => exact origin.valid
  | wrapped nested shape =>
    apply origin.valid.child (.head _)
    intro suffix
    cases shape <;> cases ctx.cfg.strict <;> rfl

private theorem inherits (shape : Layout k core p)
    (none : hasUseStrictDirective (p.code k) = false) :
    entersStrictFunction core (p.params k) = false := by
  cases shape <;> simp [Parts.code,MethodDefinitionAudit.Kind.bodyTag,ParameterAudit.Frame.node] at none
  all_goals
    simp [Parts.params,MethodDefinitionAudit.Kind.parameterTag,ParameterAudit.Frame.node,
      entersStrictFunction,none,Node.symbol,Node.children,Option.any,isBody]

/-- The parameter subtree is a genuine child except in the getter case.
Every descendant retains the same strictness query in the method and
in the ambient context because these bodies have no directive prologue. -/
theorem method_parameters_off (origin : Input ctx .MethodDefinition x)
    (d : Definition k x core p) (actual : k ≠ .getter) (offMode : hasUseStrictDirective (p.code k) = false) :
    Within x (p.params k) ∧ Valid ctx (p.params k) := by
  have mem : p.params k ∈ core.children := by
    apply List.mem_of_getElem? (i := k.paramsIndex)
    cases d.layout <;> first | contradiction | rfl
  have none := inherits d.layout offMode
  refine ⟨((ObjectMethods.core_position (.self x) d).child mem).position,
    (core_valid origin d).child mem ?_⟩
  intro rest
  simp only [childStrict,none,Bool.false_and,Bool.or_false]
  cases d.layout <;> cases ctx.cfg.strict <;> rfl

theorem method_parameters (origin : Input ctx .MethodDefinition x)
    (d : Definition k x core p) (actual : k ≠ .getter) (yes : methodBody x = true) :
    Within x (p.params k) ∧ Valid ctx (p.params k) :=
  method_parameters_off origin d actual (FunctionBody.noDirective ((methodBody_iff d).mp yes))

end Ecma262.Runtime.ExpressionCoverage.ParameterOperands
