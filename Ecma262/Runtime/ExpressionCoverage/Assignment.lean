module

public import Ecma262.Runtime.ExpressionCoverage.Assignment.Grammar

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Assignment
open Grammar ASI StrictMode ScriptSyntax LoopAudit
open StatementAudit.Bindings (Retained)
open AssignmentAudit (Form Op Operator tree middleMask rightMask)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {x y z lhs op rhs : Node} {ts : Grammar.Stream} {ρ : Env}
    {xs : List Node} {k : NT} {kind : Op}

def Pattern (ctx : Context) (x : Node) : Prop :=
  ∀ path, ∃ code, compile ctx.realm ctx.opts x path ctx.cfg false =
    .ok (.pattern (.assignment code))

/-- The recursive assumptions concern direct, retained operands only.
For a supplemental AssignmentPattern it is the replacement, with its
own licensed syntax and validation, that receives the recursive demand. -/
def Ready (ctx : Context) (x : Node) : Prop :=
  (∀ y ∈ x.children, ∀ k ∈ kinds, Input ctx k y → Typed ctx y) ∧
  (∀ y ∈ x.children, Input ctx .AssignmentPattern y → Pattern ctx y)

theorem child (ok : Valid ctx (.production .AssignmentExpression ts ρ xs))
    (mem : x ∈ xs) (p : Retained ctx.grammar k x) :
    Input ctx k x := by
  refine ⟨p,ok.child mem ?_⟩
  intro rest
  cases ctx.cfg.strict <;> cases x <;> rfl

private theorem typed_chain (h : Typed ctx x) :
    Typed ctx (.production .AssignmentExpression ts ρ [x]) := by
  intro path tail
  obtain ⟨e,compiled,m⟩ := h (0::path) tail
  refine ⟨e,?_,m.chain rfl (by decide)⟩
  apply LogicalAudit.compile_chain (by decide)
  cases tail <;> exact compiled

theorem direct (shape : Form lhs op rhs kind)
    (valid : Valid ctx (tree ts ρ lhs op rhs))
    (left : Typed ctx lhs) (right : Typed ctx rhs) : Typed ctx (tree ts ρ lhs op rhs) := by
  have ordinary := shape.direct valid.complete
  have guard : kind.allowed (AssignmentAudit.target ctx.realm ctx.opts ctx.cfg lhs) = true := by
    rw [← shape.guard (span := ts) (ρ := ρ) ordinary]
    have ok := valid.here.1
    have mode_eq : mode ctx.cfg.strict (tree ts ρ lhs op rhs) = ctx.cfg.strict := by
      cases ctx.cfg.strict <;> rfl
    rw [mode_eq] at ok
    exact ok
  intro path tail
  obtain ⟨a,l,typed⟩ := left (0::path) false
  obtain ⟨b,r,_⟩ := right (2::path) false
  have accepted : kind.allowed a.target = true := by rw [typed.target]; exact guard
  refine ⟨LogicalAudit.valueExpr (kind.code a b),?_,rfl,rfl,rfl⟩
  change LogicalAudit.compile _ _ _ _ _ _ = _
  rw [AssignmentAudit.compiled shape ordinary l r,guard,accepted]
  rfl

theorem pattern {token : Grammar.Stream}
    (sym : lhs.symbol = some .AssignmentPattern)
    (word : spelling token = [61]) (left : Pattern ctx lhs) (right : Typed ctx rhs) :
    Typed ctx (tree ts ρ lhs (.terminal token) rhs) := by
  intro path tail
  obtain ⟨p,l⟩ := left (0::path)
  obtain ⟨b,r,_⟩ := right (2::path) false
  refine ⟨{code := .destructure p b.code},?_,rfl,rfl,rfl⟩
  apply DestructuringAudit.assignment_bridge
  · have terminal : (Node.terminal token).fold (compileNode ctx.realm ctx.opts)
        (1::path) ctx.cfg false = .ok (.word [61]) :=
      Operator.compile_word (kind := .plain) (.plain word)
    unfold compile at l r
    simp only [DestructuringAudit.children,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,
      List.mapM_cons,List.mapM_nil,Nat.reduceAdd,AssignmentAudit.no_tail,
      Bool.and_false,Bool.false_and,l,terminal,r]
    rfl
  · simp [validExpressionNode,ExpressionErrors.validAssignment,sym,Supplemental.terminal,
      show (Node.terminal token).symbol = none by rfl,Node.text,Node.span,word]

theorem store (shape : Form lhs op rhs kind)
    (l : Before ctx.grammar .LeftHandSideExpression lhs)
    (r : Before ctx.grammar .AssignmentExpression rhs)
    (step : Refines ctx.grammar (tree ts ρ lhs op rhs) z)
    (mask : List Bool) (valid : Valid ctx (restoreSpans mask z))
    (children : Ready ctx (restoreSpans mask z)) : Typed ctx (restoreSpans mask z) := by
  have ready : FullyRefines ctx.grammar (tree ts ρ lhs op rhs) z :=
    ⟨step,by rw [← fullyRefined_restore mask];exact valid.complete⟩
  obtain ⟨a,b,rfl,change⟩ := shape.refined ready
  rw [AssignmentAudit.restore_tree] at valid children ⊢
  have right (ref : Refines ctx.grammar rhs b) :
      Typed ctx (restoreSpans (rightMask mask a op) b) :=
    children.1 _ (by simp [tree,Node.children]) .AssignmentExpression (by decide)
      (child valid (by simp) (r.retained ref _))
  cases change with
  | direct left next ordinary =>
    have current : Form a op b kind :=
      ⟨left.refines.symbol.symm.trans shape.left,shape.middle,
        next.refines.symbol.symm.trans shape.right⟩
    exact direct (current.restored mask) valid
      (children.1 _ (by simp [tree,Node.children]) .LeftHandSideExpression (by decide)
        (child valid (by simp) (l.retained left.refines _))) (right next.refines)
  | pattern plain literal parsed left next =>
    subst kind
    obtain ⟨lhsKind,middle,rhsKind⟩ := shape
    cases middle with
    | plain word =>
      have sym := (DestructuringAudit.refined_assignment (ts := ts) lhsKind literal word
        rhsKind parsed left next).2
      exact pattern ((AssignmentAudit.restored_symbol mask a).trans sym) word
        (children.2 _ (by simp [tree,Node.children])
          (child valid (by simp) ((before_parse parsed).retained left.refines mask)))
        (right next.refines)

/-- No assumption about acceptance of the outer assignment or alignment
of its target metadata. These follow from Valid, the actual derived row,
and the metadata of the recursive translations. -/
theorem typed (p : Input ctx .AssignmentExpression x) (children : Ready ctx x) : Typed ctx x := by
  obtain ⟨generated,valid⟩ := p
  cases generated with
  | make lic step mask =>
    cases forms lic with
    | store shape l r => exact store shape l r step mask valid children
    | inherited kind sub =>
      obtain ⟨y,rfl,ref⟩ := single step rfl
      change Valid ctx (.production .AssignmentExpression _ _ [restoreSpans mask y]) at valid
      apply typed_chain
      exact children.1 _ List.mem_cons_self _ kind
        (child valid List.mem_cons_self (sub.retained ref mask))

end Ecma262.Runtime.ExpressionCoverage.Assignment
