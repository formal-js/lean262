module

public import Ecma262.Runtime.ExpressionCoverage.UnaryCompiler

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Unary
open Grammar ASI ScriptSyntax LoopAudit SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)
open OperatorsAudit (unaryText updateText)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {c : Config} {ctx : Context} {k j : NT} {x y : Node} {xs : List Node}
    {ts us w : Stream} {ρ σ : Env} {path : List Nat} {tail inc : Bool}
    {op : Runtime.Unary} {e : Syntax.Expr}

open OperatorsAudit (rejectUnary)
open SyntaxCoverage (dispatch)

theorem chain (m : k ∈ kinds) (valid :
    validExpressionNode ctx.cfg.strict ctx.cfg.moduleGoal ctx.web (.production k ts ρ [x]) = true)
    (sub : Typed ctx x) : Typed ctx (.production k ts ρ [x]) := by
  intro path tail
  obtain ⟨e,parts,data⟩ := single m sub path tail
  refine ⟨e,?_,?_⟩
  · rw [compile_expr (List.mem_append_left _ m) valid parts .one]
    simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> rfl
  · simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> exact data.chain rfl (by decide)

theorem prefix_unary (text : spelling w = unaryText op)
    (valid : validExpressionNode ctx.cfg.strict ctx.cfg.moduleGoal ctx.web
      (.production .UnaryExpression ts ρ [.terminal w,x]) = true)
    (sub : Typed ctx x) : Typed ctx (.production .UnaryExpression ts ρ [.terminal w,x]) := by
  intro path tail
  obtain ⟨e,parts,data⟩ := pre (k := .UnaryExpression) (by decide) sub w path tail
  rw [delete_guard text data] at valid
  refine ⟨valueExpr (.unary op e.code),?_,plain (by decide) _⟩
  rw [compile_expr (by decide) ((delete_guard text data).trans valid) parts .pre,
    text,unary_dispatch]
  simpa using valid

theorem prefix_update (text : spelling w = updateText inc)
    (valid : validExpressionNode ctx.cfg.strict ctx.cfg.moduleGoal ctx.web
      (.production .UpdateExpression ts ρ [.terminal w,x]) = true)
    (sub : Typed ctx x) : Typed ctx (.production .UpdateExpression ts ρ [.terminal w,x]) := by
  intro path tail
  obtain ⟨e,parts,data⟩ := pre (k := .UpdateExpression) (by decide) sub w path tail
  have guard : (!(e.target == .invalid)) = true := (update_guard data).symm.trans valid
  refine ⟨valueExpr (.update e.code (e.target == .webCompat) inc false),?_,plain (by decide) _⟩
  rw [compile_expr (by decide) valid parts .pre,text]
  exact (update_dispatch ctx e inc false tail).trans (by simpa using guard)

theorem postfix_update (text : spelling w = updateText inc)
    (valid : validExpressionNode ctx.cfg.strict ctx.cfg.moduleGoal ctx.web
      (.production .UpdateExpression ts ρ [x,.terminal w]) = true)
    (operand : x.symbol = some .LeftHandSideExpression)
    (sub : Typed ctx x) : Typed ctx (.production .UpdateExpression ts ρ [x,.terminal w]) := by
  intro path tail
  obtain ⟨e,parts,data⟩ := post sub w path tail
  have guard : (!(e.target == .invalid)) = true := by
    rw [← update_guard data]
    cases x <;> first | contradiction | exact valid
  refine ⟨valueExpr (.update e.code (e.target == .webCompat) inc true),?_,plain (by decide) _⟩
  rw [compile_expr (by decide) valid parts .post,text]
  exact (update_dispatch ctx e inc true tail).trans (by simpa using guard)

theorem awaited (text : spelling w = [97,119,97,105,116])
    (valid : validExpressionNode ctx.cfg.strict ctx.cfg.moduleGoal ctx.web
      (.production .AwaitExpression ts ρ [.terminal w,x]) = true)
    (sub : Typed ctx x) : Typed ctx (.production .AwaitExpression ts ρ [.terminal w,x]) := by
  intro path tail
  obtain ⟨e,parts,_⟩ := pre (k := .AwaitExpression) (by decide) sub w path tail
  refine ⟨valueExpr (.await e.code),?_,plain (by decide) _⟩
  rw [compile_expr (by decide) valid parts .pre,text,await_dispatch]


theorem typed_level (p : Input ctx k x) (m : k ∈ levels)
    (children : Ready ctx x) : Typed ctx x := by
  obtain ⟨_,_,_,rfl⟩ := p.shape
  have valid := local_valid p m
  cases grammar p m with
  | chain km jm sub => exact chain km valid (child p m children (.head _) jm sub)
  | unary op text sub =>
    exact prefix_unary text valid (child p m children (.tail _ (.head _)) (by decide) sub)
  | pre plus text sub =>
    exact prefix_update text valid (child p m children (.tail _ (.head _)) (by decide) sub)
  | post plus text sub =>
    have tag {y : Node} (h : Retained ctx.grammar .LeftHandSideExpression y) :
        y.symbol = some .LeftHandSideExpression := by
      cases h with | make _ step _ => cases step <;> rfl
    exact postfix_update text valid (tag sub) (child p m children (.head _) (by decide) sub)
  | awaited text sub =>
    exact awaited text valid (child p m children (.tail _ (.head _)) (by decide) sub)

theorem typed (p : Input ctx k x) (m : k ∈ kinds) (children : Ready ctx x) : Typed ctx x :=
  typed_level p (List.mem_append_left _ m) children

theorem typed_await (p : Input ctx .AwaitExpression x) (children : Ready ctx x) : Typed ctx x :=
  typed_level p (by decide) children

end Ecma262.Runtime.ExpressionCoverage.Unary
