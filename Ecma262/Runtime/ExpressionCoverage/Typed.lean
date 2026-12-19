module

public import Ecma262.Runtime.ExpressionCoverage.Context
public import Ecma262.Runtime.AssignmentAudit

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage
open Grammar SourceCode StrictMode AnnexC ScriptSyntax LoopAudit StatementAudit
open StatementAudit.Bindings (Retained Row)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- All three judgments on a translated operand. Assignment and delete
pass through parentheses. IsIdentifierRef does not. -/
structure Metadata (ctx : Context) (x : Node) (e : Syntax.Expr) : Prop where
  target : e.target = CallAudit.targetOf (assignmentTargetType ctx.cfg.strict ctx.web x)
  deletion : (e.privateRef || e.identifier.isSome || e.oversizedIdentifier.isSome) =
    (ExpressionErrors.shape ctx.cfg.strict false x).restrictedDelete
  identifier : e.isIdentifierRef = isIdentifierRef x

def Typed (ctx : Context) (x : Node) :=
  ∀ path tail, ∃ e, compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.expr e) ∧ Metadata ctx x e

structure Input (ctx : Context) (k : NT) (x : Node) : Prop where
  generated : Retained ctx.grammar k x
  valid : Valid ctx x

variable {ctx : Context} {x y n : Node} {k : NT} {ts : Grammar.Stream} {ρ : Env}
    {xs : List Node} {path : List Nat} {e : Syntax.Expr}

theorem Input.shape (p : Input ctx k x) : ∃ ts ρ xs, x = .production k ts ρ xs := by
  cases p.generated with
  | make _ step mask => cases step <;> exact ⟨_,_,_,rfl⟩

theorem Typed.expression (ok : Typed ctx x) (path : List Nat) (tail : Bool) :
    ctx.expression x path tail := by
  obtain ⟨e,h,_⟩ := ok path tail
  exact ⟨_,h⟩

theorem Metadata.chain (m : Metadata ctx x e) (pass : ExpressionErrors.chain k = true)
    (ordinary : k ∈ SyntaxCoverage.binaryLevels ++
      [.UnaryExpression,.UpdateExpression,.AssignmentExpression,.LeftHandSideExpression,.NewExpression]) :
    Metadata ctx (.production k ts ρ [x]) e := by
  have propagate (a b : Bool) :
      ExpressionErrors.shape a b (.production k ts ρ [x]) = ExpressionErrors.shape a b x := by
    simp only [SyntaxCoverage.binaryLevels,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at ordinary
    rcases ordinary with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_ <;> subst k <;>
      first | contradiction | rfl

  refine ⟨?_,?_,?_⟩
  · rw [assignmentTargetType,propagate];exact m.target
  · rw [propagate];exact m.deletion
  · rw [isIdentifierRef,propagate];exact m.identifier

theorem Input.symbol_eq {ctx : Context} {k : NT} {y : Node} (p : Input ctx k y) :
    y.symbol = some k := by
  obtain ⟨_,_,_,rfl⟩ := p.shape
  rfl

end Ecma262.Runtime.ExpressionCoverage
