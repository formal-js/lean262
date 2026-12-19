module

public import Ecma262.Runtime.ExpressionCoverage.Primary.Grammar

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Primary
open Grammar ScriptSyntax LoopAudit
open LogicalAudit (compile_chain)

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {ctx : Context} {k : NT} {x : Node} {ts us l r : Stream} {ρ σ : Env}
    {xs ys : List Node} {e : Syntax.Expr} {path : List Nat} {tail : Bool}

/-- All direct productions except IdentifierReference and the refined
parenthesized expression have a fresh, invalid assignment target and no
other reference metadata. The primary wrapper can therefore copy the
compiled child unchanged in every case. -/
theorem same_shape (m : k ∈ direct) (strict web : Bool) :
    ExpressionErrors.shape strict web (.production .PrimaryExpression ts ρ
      [.production k us σ ys]) = ExpressionErrors.shape strict web (.production k us σ ys) := by
  simp only [direct,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | rfl | skip
  all_goals
    conv => rhs; unfold ExpressionErrors.shape; rw [Node.fold]
    generalize Node.foldChildren _ ys = below
    cases below with
    | nil => rfl
    | cons _ rest => cases rest <;> rfl

theorem operand (m : k ∈ direct) (sub : Typed ctx (.production k us σ ys)) :
    Typed ctx (.production .PrimaryExpression ts ρ [.production k us σ ys]) := by
  intro path tail
  obtain ⟨e,done,h⟩ := sub (0::path) tail
  refine ⟨e,?_,?_,?_,?_⟩
  · apply compile_chain (by decide)
    simpa only [LoopAudit.compile,LogicalAudit.compile,show (NT.PrimaryExpression != .CoalesceExpressionHead) = true by rfl,
      Bool.and_true,Bool.true_and] using done
  · rw [assignmentTargetType,same_shape m]; exact h.target
  · rw [same_shape m]; exact h.deletion
  · rw [isIdentifierRef,same_shape m]; exact h.identifier

theorem this_program (word : spelling l = [116,104,105,115]) :
    compile ctx.realm ctx.opts (.production .PrimaryExpression ts ρ [.terminal l])
      path ctx.cfg tail = .ok (.expr {code := .this}) := by
  change SyntaxCoverage.dispatch ctx.realm ctx.cfg ctx.opts tail .PrimaryExpression
    [.word (spelling l)] = _
  rw [word]
  rfl

theorem regexp_program (t : Token) (sub : List Node) :
    let token := Node.token .RegularExpressionLiteral t sub
    compile ctx.realm ctx.opts (.production .PrimaryExpression ts ρ [token]) path ctx.cfg tail =
      .ok (.expr {code := .regExp token}) :=
  rfl

theorem group_program (left : spelling l = [40]) (right : spelling r = [41])
    (done : compile ctx.realm ctx.opts x (1::path) ctx.cfg tail = .ok (.expr e)) :
    compile ctx.realm ctx.opts (.production .ParenthesizedExpression ts ρ [.terminal l,x,.terminal r])
      path ctx.cfg tail = .ok (.expr {e with isIdentifierRef := false}) := by
  have ps : pieces ctx.realm ctx.opts .ParenthesizedExpression [.terminal l,x,.terminal r]
      path ctx.cfg tail = .ok [.word [40],.expr e,.word [41]] := by
    rw [← left,← right]
    unfold compile at done
    cases tail <;> simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,
      List.mapM_cons,List.mapM_nil] <;> erw [done] <;> rfl
  conv =>
    lhs; whnf; arg 2
    change pieces ctx.realm ctx.opts .ParenthesizedExpression [.terminal l,x,.terminal r] path ctx.cfg tail
    rw [ps]
  rfl

/-- Parentheses preserve reference-ness for delete and assignment. Only
the IsIdentifierRef bit is cleared, with the same evaluation and tail flag. -/
theorem parentheses (left : spelling l = [40]) (right : spelling r = [41])
    (sub : Typed ctx (.production .Expression us σ ys)) :
    Typed ctx (.production .ParenthesizedExpression ts ρ
      [.terminal l,.production .Expression us σ ys,.terminal r]) := by
  intro path tail
  obtain ⟨e,done,h⟩ := sub (1::path) tail
  exact ⟨_,group_program left right done,h.target,h.deletion,rfl⟩

end Ecma262.Runtime.ExpressionCoverage.Primary
