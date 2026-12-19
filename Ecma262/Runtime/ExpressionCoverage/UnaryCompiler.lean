module

public import Ecma262.Runtime.ExpressionCoverage.UnaryGrammar
public import Ecma262.Runtime.OperatorsAudit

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

open SyntaxCoverage (dispatch)
open OperatorsAudit (rejectUnary)

inductive Parts : List Piece → Prop
  | one : Parts [.expr z]
  | pre : Parts [.word sym,.expr z]
  | post : Parts [.expr z,.word sym]

theorem compile_expr (m : k ∈ levels)
    (valid : validExpressionNode ctx.cfg.strict ctx.cfg.moduleGoal ctx.web (.production k ts ρ xs) = true)
    (seq : pieces ctx.realm ctx.opts k xs path ctx.cfg tail = .ok parts)
    (form : Parts parts) :
    compile ctx.realm ctx.opts (.production k ts ρ xs) path ctx.cfg tail =
      dispatch ctx.realm ctx.cfg ctx.opts tail k parts := by
  simp only [levels,kinds,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
  unfold Context.web at valid
  rcases m with rfl|rfl|rfl
  all_goals
    conv =>
      lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [valid]; whnf; arg 2
      change pieces ctx.realm ctx.opts _ xs path ctx.cfg tail
      rw [seq]
    cases form <;> rfl

theorem single (m : k ∈ kinds) (sub : Typed ctx x) (path : List Nat) (tail : Bool) :
    ∃ e, pieces ctx.realm ctx.opts k [x] path ctx.cfg tail = .ok [.expr e] ∧ Metadata ctx x e := by
  obtain ⟨e,done,metadata⟩ := sub (0::path) (Tail.child k [x] 0 && tail)
  refine ⟨e,?_,metadata⟩
  unfold compile at done
  simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil,done]
  simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl <;> rfl

theorem pre (m : k ∈ levels) (sub : Typed ctx x) (w : Stream) (path : List Nat) (tail : Bool) :
    ∃ e, pieces ctx.realm ctx.opts k [.terminal w,x] path ctx.cfg tail =
      .ok [.word (spelling w),.expr e] ∧ Metadata ctx x e := by
  obtain ⟨e,done,metadata⟩ := sub (1::path) (Tail.child k [.terminal w,x] 1 && tail)
  refine ⟨e,?_,metadata⟩
  unfold compile at done
  simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil,done]
  simp only [levels,kinds,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl <;> rfl

theorem post (sub : Typed ctx x) (w : Stream) (path : List Nat) (tail : Bool) :
    ∃ e, pieces ctx.realm ctx.opts .UpdateExpression [x,.terminal w] path ctx.cfg tail =
      .ok [.expr e,.word (spelling w)] ∧ Metadata ctx x e := by
  obtain ⟨e,done,metadata⟩ := sub (0::path) (Tail.child .UpdateExpression [x,.terminal w] 0 && tail)
  refine ⟨e,?_,metadata⟩
  unfold compile at done
  simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil,done]
  rfl


def valueExpr (c : IR.Code) : Syntax.Expr := {code := c}

theorem plain (m : k ∈ levels) (p : IR.Code) :
    Metadata ctx (.production k ts ρ [x,y]) (valueExpr p) := by
  simp only [levels,kinds,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl <;> exact ⟨rfl,rfl,rfl⟩

/-- A strict delete guard computed from syntax agrees with the actual
compiler guard, including references carried through parentheses. -/
theorem delete_guard (text : spelling w = unaryText op) (data : Metadata ctx x e) :
    validExpressionNode ctx.cfg.strict ctx.cfg.moduleGoal ctx.web
      (.production .UnaryExpression ts ρ [.terminal w,x]) =
        !(rejectUnary ctx.cfg e op) := by
  change (!(true && (spelling w == [100,101,108,101,116,101])) || validDeleteOperand _ x) = _
  rw [text]
  cases op <;> try rfl
  unfold rejectUnary
  rw [data.deletion]
  unfold validDeleteOperand
  cases ctx.cfg.strict <;> first | rfl | simp [unaryText]

theorem update_guard (data : Metadata ctx x e) :
    (assignmentTargetType ctx.cfg.strict ctx.web x != .invalid) = !(e.target == .invalid) := by
  rw [data.target]
  cases assignmentTargetType ctx.cfg.strict ctx.web x <;> rfl

theorem unary_dispatch (ctx : Context) (e : Syntax.Expr) (op : Runtime.Unary) (tail : Bool) :
    dispatch ctx.realm ctx.cfg ctx.opts tail .UnaryExpression [.word (unaryText op),.expr e] =
      if rejectUnary ctx.cfg e op then .error .syntaxError
      else .ok (.expr (valueExpr (.unary op e.code))) := by
  have eq : Syntax.production ctx.realm ctx.cfg ctx.opts.legacyCallTargets .UnaryExpression
      [.word (unaryText op),.expression e] tail =
      (if rejectUnary ctx.cfg e op then .error .syntaxError
       else .ok (Syntax.result (.unary op e.code))) := by cases op <;> rfl
  change (do return ofPart (← Syntax.production ctx.realm ctx.cfg ctx.opts.legacyCallTargets
    .UnaryExpression [.word (unaryText op),.expression e] tail) : Syntax.Translation Piece) = _
  rw [eq]
  split <;> rfl

theorem update_dispatch (ctx : Context) (e : Syntax.Expr) (inc post tail : Bool) :
    dispatch ctx.realm ctx.cfg ctx.opts tail .UpdateExpression
      (if post then [.expr e,.word (updateText inc)] else [.word (updateText inc),.expr e]) =
      if e.target == .invalid then .error .syntaxError
      else .ok (.expr (valueExpr (.update e.code (e.target == .webCompat) inc post))) := by
  cases e with
  | mk code target => cases target <;> cases inc <;> cases post <;> rfl

theorem await_dispatch (ctx : Context) (e : Syntax.Expr) (tail : Bool) :
    dispatch ctx.realm ctx.cfg ctx.opts tail .AwaitExpression [.word [97,119,97,105,116],.expr e] =
      .ok (.expr (valueExpr (.await e.code))) := rfl

end Ecma262.Runtime.ExpressionCoverage.Unary
