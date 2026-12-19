module

public import Ecma262.Runtime.ExpressionCoverage.Functions.Returns
public import Ecma262.Runtime.ExpressionCoverage.ObjectMethods
public import Ecma262.Runtime.ExpressionCoverage.ObjectsMethods
public import Ecma262.Runtime.ExpressionCoverage.FunctionBody.Definitions

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.ObjectMethods.Returns
open Grammar AnnexC StrictMode SourceCode MethodDefinitionAudit
open ParameterAudit (Frame)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {ctx : Context} {k : MethodDefinitionAudit.Kind} {x core : Node}
    {p : Parts} {j : NT} {path : List Nat}

theorem member (shape : Layout k core p) : p.code k ∈ core.children := by
  cases shape <;> simp [Node.children,Parts.code,MethodDefinitionAudit.Kind.bodyTag]

theorem position (d : Definition k x core p) : Within x (p.code k) := by
  have here : Within x core := by
    cases d
    · exact .self _
    · exact ⟨[0],rfl⟩
  exact (here.child (member d.layout)).position

private theorem coreInput (input : Input ctx .MethodDefinition x) (d : Definition k x core p) :
    ∃ j ∈ Objects.methodSymbols, Input ctx j core := by
  cases d with
  | direct => exact ⟨_,by decide,input⟩
  | wrapped nested shape =>
    cases shape <;> try contradiction
    all_goals
      have sub := Objects.method_sub input (by decide) (.head _) (by decide)
      exact ⟨_,by decide,sub⟩

private theorem fresh (shape : Layout k core p) (none : hasUseStrictDirective (p.code k) = false) :
    entersStrictFunction core (p.code k) = false := by
  cases shape <;> simp [Parts.code,MethodDefinitionAudit.Kind.bodyTag,Frame.node] at none
  all_goals
    simp [Parts.code,MethodDefinitionAudit.Kind.bodyTag,Frame.node,entersStrictFunction,none,
      Node.symbol,Node.children,Option.any,isBody]

theorem input_off (src : Input ctx .MethodDefinition x) (d : Definition k x core p)
    (offMode : hasUseStrictDirective (p.code k) = false) :
    Input ctx k.bodyTag (p.code k) := by
  obtain ⟨_,m,h⟩ := coreInput src d
  obtain ⟨_,_,_,rfl⟩ := h.shape
  obtain ⟨_,_,row⟩ := Objects.grammar h (List.mem_append_right _ m)
  have none := fresh d.layout offMode
  refine ⟨Objects.called row (member d.layout),h.valid.child (member d.layout) ?_⟩
  intro rest
  simp only [childStrict,none,Bool.false_and,Bool.or_false]
  simp only [Objects.methodSymbols,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl <;> cases ctx.cfg.strict <;> rfl

theorem input (src : Input ctx .MethodDefinition x) (d : Definition k x core p)
    (simple : FunctionBody.simple (p.code k) = true) :
    Input ctx k.bodyTag (p.code k) :=
  input_off src d (FunctionBody.noDirective simple)

private theorem labels (test : FunctionBody.simple x = true) (cfg : Config) :
    validLabelsFor cfg x = true := by
  exact (Functions.Returns.checks test cfg).2

theorem body (src : Input ctx .MethodDefinition x) (d : Definition k x core p)
    (test : FunctionBody.simple (p.code k) = true) (expr : FunctionBody.Expressions ctx (p.code k))
    (pass : checkFunction ctx.cfg core = .ok ())
    (params : ParameterAudit.inputs ctx.realm ctx.opts (p.inner ctx.cfg k) (0::path) (p.params k)) :
    ∃ program, Objects.Body ctx core k p path program := by
  have same : p.inner ctx.cfg k = ctx.cfg := by simp [Parts.inner,FunctionBody.noDirective test]
  have tags : k.bodyTag ∈ FunctionBody.kinds := by cases k <;> decide
  obtain ⟨program,done⟩ := FunctionBody.compiled (input src d test) tags test expr
    (1::path) (Tail.functionRoot (p.inner ctx.cfg k).strict (p.code k))
  refine ⟨program,pass,params,?_,done.lexical,labels test _,?_⟩
  · rw [same] at done ⊢
    exact done.translated
  · rw [done.freeBreak,done.freeContinue,done.namesValid]
    rfl

end Ecma262.Runtime.ExpressionCoverage.ObjectMethods.Returns
