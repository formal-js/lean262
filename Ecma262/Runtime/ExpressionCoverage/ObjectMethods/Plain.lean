module

public import Ecma262.Runtime.ExpressionCoverage.ObjectMethods.Parameters

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.ObjectMethods
open Grammar SourceCode AnnexC StrictMode MethodDefinitionAudit
open StatementAudit.Hoistable (operands tree_operands)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {ctx : Context} {k : MethodDefinitionAudit.Kind} {x core : Node} {p : Parts}
    {path : List Nat}

def identifierParameters (x : Node) :=
  !x.contains .Initializer && !x.contains .BindingPattern

def emptyCode (body : Node) : Bool :=
  if body.symbol == some .FunctionBody then
    match body.children with
    | [.production .FunctionStatementList _ _ []] => true
    | _ => false
  else
    match body.children with
    | [.production .FunctionBody _ _ [.production .FunctionStatementList _ _ []]] => true
    | _ => false

/-- The last five nodes start with the formal parameters (or the open
parenthesis for a getter) and end with the body and closing brace.
The key is handled separately, so computed property names can recur. -/
def plain (x : Node) : Bool :=
  let children := (Grammar.Classes.definition x).children.reverse
  x.symbol == some .MethodDefinition && children[4]?.any identifierParameters &&
    children[1]?.any emptyCode

theorem plain_fields (d : Definition k x core p) :
    plain x = true ↔ (p.params k).contains .Initializer = false ∧
      (p.params k).contains .BindingPattern = false ∧ emptyCode (p.code k) = true := by
  have shape : plain x = (identifierParameters (p.params k) && emptyCode (p.code k)) := by
    cases d <;> rename_i nesting layout <;> cases layout <;> first | contradiction | rfl
  simp [shape,identifierParameters,and_assoc]

theorem empty_body (code : emptyCode (p.code k) = true)
    (pass : checkFunction ctx.cfg core = .ok ())
    (params : ParameterAudit.inputs ctx.realm ctx.opts (p.inner ctx.cfg k) (0::path) (p.params k)) :
    ∃ program, Objects.Body ctx core k p path program := by
  rcases p with ⟨name,formal,⟨tokens,env,xs⟩⟩
  cases k <;> simp [emptyCode,Parts.code,MethodDefinitionAudit.Kind.bodyTag,ParameterAudit.Frame.node,
    Node.symbol,Node.children] at code
  all_goals
    split at code <;> try contradiction
    exact ⟨{code := .empty},pass,params,rfl,rfl,rfl,rfl⟩

end Ecma262.Runtime.ExpressionCoverage.ObjectMethods
