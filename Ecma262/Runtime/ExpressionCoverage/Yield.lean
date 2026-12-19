module

public import Ecma262.Runtime.ExpressionCoverage.YieldGrammar

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Yield
open Grammar ASI ScriptSyntax LoopAudit SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {c : Config} {ctx : Context} {k : NT} {x y : Node} {xs : List Node}
    {ts us w star : Stream} {ρ σ : Env} {path : List Nat} {tail : Bool} {e : Syntax.Expr}

/-- The lowered YieldExpression. A delegating yield always has an operand. -/
def result (arg : Option IR.Code) (delegate : Bool) : Syntax.Expr :=
  {code := match arg with
    | none => .yieldEmpty
    | some x => .yield x delegate}

theorem bare (ctx : Context) (path : List Nat) (tail : Bool) :
    compile ctx.realm ctx.opts (.production .YieldExpression ts ρ [.terminal w]) path ctx.cfg tail =
      .ok (.expr (result none false)) := rfl

theorem direct
    (child : compile ctx.realm ctx.opts x (1::path) ctx.cfg false = .ok (.expr e)) :
    compile ctx.realm ctx.opts (.production .YieldExpression ts ρ [.terminal w,x]) path ctx.cfg tail =
      .ok (.expr (result (some e.code) false)) := by
  have seq : pieces ctx.realm ctx.opts .YieldExpression [.terminal w,x] path ctx.cfg tail =
      .ok [.word (spelling w),.expr e] := by
    unfold compile at child
    have no : (Tail.child .YieldExpression [.terminal w,x] 1 && tail) = false := by cases tail <;> rfl
    simp only [pieces, Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
      List.mapM_nil,no,child]
    rfl
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
    change pieces ctx.realm ctx.opts .YieldExpression [.terminal w,x] path ctx.cfg tail
    rw [seq]
  rfl

theorem delegate
    (child : compile ctx.realm ctx.opts x (2::path) ctx.cfg false = .ok (.expr e)) :
    compile ctx.realm ctx.opts (.production .YieldExpression ts ρ [.terminal w,.terminal star,x])
      path ctx.cfg tail = .ok (.expr (result (some e.code) true)) := by
  have seq : pieces ctx.realm ctx.opts .YieldExpression [.terminal w,.terminal star,x] path ctx.cfg tail =
      .ok [.word (spelling w),.word (spelling star),.expr e] := by
    unfold compile at child
    have no : (Tail.child .YieldExpression [.terminal w,.terminal star,x] 2 && tail) = false := by cases tail <;> rfl
    simp only [pieces, Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
      List.mapM_nil,no,child]
    rfl
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
    change pieces ctx.realm ctx.opts .YieldExpression [.terminal w,.terminal star,x] path ctx.cfg tail
    rw [seq]
  rfl


theorem init
    (child : compile ctx.realm ctx.opts x (1::path) ctx.cfg false = .ok (.expr e)) :
    compile ctx.realm ctx.opts (.production .Initializer ts ρ [.terminal w,x])
      path ctx.cfg tail = .ok (.expr e) := by
  have seq : pieces ctx.realm ctx.opts .Initializer [.terminal w,x] path ctx.cfg tail =
      .ok [.word (spelling w),.expr e] := by
    unfold compile at child
    have no : (Tail.child .Initializer [.terminal w,x] 1 && tail) = false := by cases tail <;> rfl
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
      List.mapM_nil,no,child]
    rfl
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
    change pieces ctx.realm ctx.opts .Initializer [.terminal w,x] path ctx.cfg tail
    rw [seq]
  rfl

/-- Initializer passes through the complete expression record. This
preserves any named-evaluation behaviour for an anonymous definition. -/
theorem initialized (p : Input ctx .Initializer x) (children : Ready ctx x) :
    ∃ ts ρ w rhs, x = .production .Initializer ts ρ [.terminal w,rhs] ∧ spelling w = [61] ∧
      Input ctx .AssignmentExpression rhs ∧ ∀ path tail, ∃ e,
      compile ctx.realm ctx.opts rhs (1::path) ctx.cfg false = .ok (.expr e) ∧
      compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.expr e) ∧ Metadata ctx rhs e := by
  obtain ⟨_,_,_,rfl⟩ := p.shape
  cases grammar p (.inr rfl) with
  | init eq generated =>
    have input := operand p (.inr rfl) (.tail _ (.head _)) generated
    refine ⟨_,_,_,_,rfl,eq,input,?_⟩
    intro path tail
    obtain ⟨e,h,data⟩ := children _ (.tail _ (.head _)) input (1::path) false
    exact ⟨e,h,init h,data⟩

theorem initializer (p : Input ctx .Initializer x) (children : Ready ctx x)
    (path : List Nat) (tail : Bool) : ctx.expression x path tail := by
  obtain ⟨_,_,_,_,_,_,_,outputs⟩ := initialized p children
  obtain ⟨e,_,answer,_⟩ := outputs path tail
  exact ⟨e,answer⟩

/-- Bare, ordinary and delegated yield each produce a value. Their
assignment operands are translated outside tail position at the index
selected by the actual grammar, even with a tail-position parent. -/
theorem typed (p : Input ctx .YieldExpression x) (children : Ready ctx x) : Typed ctx x := by
  obtain ⟨_,_,_,rfl⟩ := p.shape
  intro path tail
  cases grammar p (.inl rfl) with
  | bare => exact ⟨_,bare ctx path tail,rfl,rfl,rfl⟩
  | direct _ generated =>
    have input := operand p (.inl rfl) (.tail _ (.head _)) generated
    obtain ⟨_,h,_⟩ := children _ (.tail _ (.head _)) input (1::path) false
    exact ⟨_,direct h,rfl,rfl,rfl⟩
  | delegate _ _ generated =>
    have input := operand p (.inl rfl) (.tail _ (.tail _ (.head _))) generated
    obtain ⟨_,h,_⟩ := children _ (.tail _ (.tail _ (.head _))) input (2::path) false
    exact ⟨_,delegate h,rfl,rfl,rfl⟩

end Ecma262.Runtime.ExpressionCoverage.Yield
