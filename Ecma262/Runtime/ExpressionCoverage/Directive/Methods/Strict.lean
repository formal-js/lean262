module

public import Ecma262.Runtime.ExpressionCoverage.Directive.Methods.Paths
public import Ecma262.Runtime.ExpressionCoverage.Directive.Base
public import Ecma262.Runtime.ExpressionCoverage.Directive.Body

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Directive
open Grammar SourceCode StrictMode AnnexC MethodDefinitionAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {ctx : Context} {k : MethodDefinitionAudit.Kind} {x core : Node}
    {p : Parts} {path : List Nat}

/-- The method key and parameter syntax are checked separately. The
test accepts the supported statement sequences with or without a
strict directive, independent of the method's grammar wrapper. -/
def methodBody (x : Node) : Bool :=
  x.symbol == some .MethodDefinition &&
    (Grammar.Classes.definition x).children.reverse[1]?.any body

theorem methodBody_iff (d : Definition k x core p) :
    methodBody x = true ↔ body (p.code k) = true := by
  cases d <;> rename_i nesting layout <;> cases layout <;> first | contradiction | rfl

theorem methodBody_extend (yes : ParameterOperands.methodBody x = true) : methodBody x = true := by
  obtain ⟨tag,test⟩ := Bool.and_eq_true_iff.mp yes
  apply Bool.and_eq_true_iff.mpr
  refine ⟨tag,?_⟩
  cases h : (Grammar.Classes.definition x).children.reverse[1]? <;> rw [h] at test
  · contradiction
  exact old test

theorem method_parameters_enter (d : Definition k x core p) (actual : k ≠ .getter)
    (directive : hasUseStrictDirective (p.code k) = true) : Enters x (p.params k) := by
  obtain ⟨pos,strict⟩ := method_parameter_path d actual
  exact ⟨_,pos,fun outer pending => by rw [strict,directive,Bool.or_true]⟩

theorem method_code_enters (d : Definition k x core p)
    (directive : hasUseStrictDirective (p.code k) = true) : Enters x (p.code k) := by
  obtain ⟨pos,strict⟩ := method_code_path d
  exact ⟨_,pos,fun outer pending => by rw [strict,directive,Bool.or_true]⟩

theorem strict_parameters (origin : Input ctx .MethodDefinition x) (s : Supply ctx x)
    (d : Definition k x core p) (ops : Operands k p)
    (directive : hasUseStrictDirective (p.code k) = true) (path : List Nat) :
    StatementAudit.Hoistable.operands ctx.realm ctx.opts (p.inner ctx.cfg k) path (p.params k) := by
  by_cases getter : k = .getter
  · subst k
    cases d.layout
    trivial
  have same : p.inner ctx.cfg k = (Classes.strict ctx).cfg := by
    simp [Parts.inner,directive,Classes.strict]
  have site := method_parameters_enter d getter directive
  have params := input s origin.valid site (k := k.parameterTag) rfl
  rw [same]
  exact ParameterOperands.layout (innerSupply s site) ops.2 (.self _) params.valid path

theorem strict_body (origin : Input ctx .MethodDefinition x) (s : Supply ctx x)
    (d : Definition k x core p) (yes : body (p.code k) = true)
    (directive : hasUseStrictDirective (p.code k) = true)
    (pass : checkFunction ctx.cfg core = .ok ())
    (params : ParameterAudit.inputs ctx.realm ctx.opts (p.inner ctx.cfg k) (0::path) (p.params k)) :
    ∃ program, Objects.Body ctx core k p path program := by
  have same : p.inner ctx.cfg k = (Classes.strict ctx).cfg := by
    simp [Parts.inner,directive,Classes.strict]
  have site := method_code_enters d directive
  have code := input s origin.valid site (k := k.bodyTag) rfl
  have tags : k.bodyTag ∈ FunctionBody.kinds := by cases k <;> decide
  have expr := FunctionBody.Expressions.of_smaller (innerSupply s site).smaller (.self _)
  obtain ⟨program,done⟩ := compiled code tags yes expr
    (1::path) (Tail.functionRoot (p.inner ctx.cfg k).strict (p.code k))
  refine ⟨program,pass,params,?_,done.lexical,(checks yes _).2,?_⟩
  · rw [same] at done ⊢
    exact done.translated
  · rw [done.freeBreak,done.freeContinue,done.namesValid]
    rfl

end Ecma262.Runtime.ExpressionCoverage.Directive
