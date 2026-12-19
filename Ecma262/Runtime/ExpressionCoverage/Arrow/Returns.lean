module

public import Ecma262.Runtime.ExpressionCoverage.Arrow
public import Ecma262.Runtime.ExpressionCoverage.FunctionBody.Definitions

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Arrow.Returns
open Grammar SourceCode StrictMode AnnexC ArrowAudit
open StatementAudit.Hoistable (tree_operands)

variable {ctx : Context} {x n head params body : Node} {src : Source}
    {k : NT} {addr : List Nat}

private def braces (node : Node) :=
  match node.children with
  | [_,code,_] => FunctionBody.simple code
  | _ => false

private def withBlock (x : Node) :=
  match x.children with
  | [head,_,body] | [_,head,_,body] =>
    !head.contains .Initializer && !head.contains .BindingPattern && braces body
  | _ => false

/-- Concise expressions and blocks of simple statements. Each expression
can itself contain nested functions. -/
def plain (x : Node) : Bool := Arrow.plain x || withBlock x

theorem extend (old : Arrow.plain x = true) : plain x = true := by
  simp [plain,old]

private theorem fields (test : withBlock x = true) (shape : Shape k x head params body) :
    head.contains .Initializer = false ∧ head.contains .BindingPattern = false ∧
      braces body = true := by
  cases shape <;> simpa [withBlock,Node.children,and_assoc] using test

/-- The block test excludes local strict directives. Each return operand thus uses the same strictness as the
arrow, so the ordinary structural induction hypothesis applies. -/
theorem operands (p : Input ctx k x) (ih : Smaller ctx x)
    (yes : plain x = true) : Arrow.Operands ctx x := by
  rcases Bool.or_eq_true_iff.mp yes with old|block
  · exact Arrow.plain_operands old
  constructor
  · intro j hd ps bd form path
    obtain ⟨a,b,_⟩ := fields block form
    exact tree_operands a b
  intro j hd ps ts ρ l f u form _ path
  have eq : k = j := by
    have left : x.symbol = some k := by obtain ⟨_,_,_,rfl⟩ := p.shape; rfl
    have right : x.symbol = some j := by cases form <;> rfl
    exact Option.some.inj (left.symm.trans right)
  subst j
  exact FunctionBody.Braces.body p form (fields block form).2.2
    (FunctionBody.Expressions.of_smaller ih (FunctionBody.Braces.position form)) path

theorem typed_plain (p : Input ctx k x) (m : k ∈ kinds)
    (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (query : atPath (scriptIsStrict n) n addr = some ctx.cfg.strict)
    (aligned : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (ih : Smaller ctx x) (yes : plain x = true) : Typed ctx x :=
  typed_script p m ok found query aligned ih (operands p ih yes)

end Ecma262.Runtime.ExpressionCoverage.Arrow.Returns
