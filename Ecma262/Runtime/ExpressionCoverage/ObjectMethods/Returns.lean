module

public import Ecma262.Runtime.ExpressionCoverage.ObjectMethods.Returns.Body

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.ObjectMethods.Returns
open Grammar AnnexC StrictMode SourceCode MethodDefinitionAudit
open StatementAudit.Hoistable (tree_operands)

variable {ctx : Context} {k : MethodDefinitionAudit.Kind} {x core n : Node}
    {p : Parts} {addr : List Nat} {src : Source}

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- Identifier parameters and a list of supported simple statements.
Neither the computed key nor the return expression is restricted. -/
def plain (x : Node) : Bool :=
  let children := (Grammar.Classes.definition x).children.reverse
  x.symbol == some .MethodDefinition && children[4]?.any identifierParameters &&
    children[1]?.any FunctionBody.simple

theorem fields (d : Definition k x core p) :
    plain x = true ↔ (p.params k).contains .Initializer = false ∧
      (p.params k).contains .BindingPattern = false ∧ FunctionBody.simple (p.code k) = true := by
  have shape : plain x = (identifierParameters (p.params k) && FunctionBody.simple (p.code k)) := by
    cases d <;> rename_i nesting layout <;> cases layout <;> first | contradiction | rfl
  simp [shape,identifierParameters,and_assoc]

theorem extend (input : Input ctx .MethodDefinition x) (old : ObjectMethods.plain x = true) :
    plain x = true := by
  obtain ⟨_,_,_,d,_⟩ := Objects.method_form input.generated
  obtain ⟨a,b,empty⟩ := (ObjectMethods.plain_fields d).mp old
  refine (fields d).mpr ⟨a,b,?_⟩
  unfold emptyCode at empty
  split at empty
  all_goals
    split at empty <;> try contradiction
    all_goals
      rename_i eq
      simp [Parts.code,ParameterAudit.Frame.node,Node.children] at eq
      cases d.layout <;> simp_all [Parts.code,ParameterAudit.Frame.node,
        MethodDefinitionAudit.Kind.bodyTag,Node.symbol] <;> rfl

theorem children (origin : Input ctx .MethodDefinition x) (yes : plain x = true)
    (expr : ∀ k core p, Definition k x core p → FunctionBody.Expressions ctx (p.code k)) :
    ObjectMethods.Children ctx x where
  parameters _ _ _ d _ _ :=
    tree_operands ((fields d).mp yes).1 ((fields d).mp yes).2.1
  code _ _ _ d _ _ := body origin d ((fields d).mp yes).2.2 (expr _ _ _ d)

theorem method_of_expressions (origin : Input ctx .MethodDefinition x)
    (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (query : atPath (scriptIsStrict n) n addr = some ctx.cfg.strict)
    (aligned : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (expr : ∀ k core p, Definition k x core p → FunctionBody.Expressions ctx (p.code k))
    (yes : plain x = true) : Objects.Method ctx x :=
  method_of_children ok found query aligned (children origin yes expr)

theorem method (origin : Input ctx .MethodDefinition x)
    (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (query : atPath (scriptIsStrict n) n addr = some ctx.cfg.strict)
    (aligned : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (ih : Smaller ctx x) (yes : plain x = true) : Objects.Method ctx x :=
  method_of_expressions origin ok found query aligned
    (fun _ _ _ d => FunctionBody.Expressions.of_smaller ih (position d)) yes

end Ecma262.Runtime.ExpressionCoverage.ObjectMethods.Returns
