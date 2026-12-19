module

public import Ecma262.Runtime.AssignmentAudit.Grammar
public import Ecma262.Runtime.CallAudit

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.AssignmentAudit
open Grammar ScriptSyntax LogicalAudit
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {r : Realm} {opts : Options} {cfg : Config} {path : List Nat} {tail : Bool}
    {lhs op rhs : Node} {kind : Op} {span : Stream} {ρ : Env} {x y : Syntax.Expr}

/-- A raw literal on the left of plain assignment has a mandatory
supplemental parse. This condition selects the non-pattern branch only. -/
def Direct (lhs : Node) : Op → Prop
  | .plain => isDestructuring lhs = false
  | _ => True

def Op.allowed (target : Syntax.Target) : Op → Bool
  | .logical _ => target == .simple
  | _ => target != .invalid

def Op.program (r : Realm) (x y : Syntax.Expr) : Op → Program Value
  | .plain => assign r (x.eval r) (x.target == .webCompat) x.assignedName (y.rhs r)
  | .compound b => compoundAssign r (x.eval r) (x.target == .webCompat) b (y.eval r)
  | .logical l => logicalAssign r (x.eval r) x.assignedName l (y.rhs r)

def Op.code (x y : Syntax.Expr) : Op → IR.Code
  | .plain => .assign x.code (x.target == .webCompat) x.assignedName y.code
  | .compound b => .compoundAssign x.code (x.target == .webCompat) b y.code
  | .logical l => .logicalAssign x.code x.assignedName l y.code

/-- The lowered assignment evaluates its program. -/
theorem Op.eval_code (r : Realm) (x y : Syntax.Expr) (kind : Op) :
    (valueExpr (kind.code x y)).eval r = (do return .value (← kind.program r x y)) := by
  cases kind <;> rfl

def target (r : Realm) (opts : Options) (cfg : Config) (lhs : Node) :=
  CallAudit.targetOf (assignmentTargetType cfg.strict (r.browser || opts.legacyCallTargets) lhs)

theorem Form.guard (form : Form lhs op rhs kind) (direct : Direct lhs kind) :
    validExpressionNode cfg.strict cfg.moduleGoal (r.browser || opts.legacyCallTargets)
      (tree span ρ lhs op rhs) = kind.allowed (target r opts cfg lhs) := by
  obtain ⟨l,m,_⟩ := form
  unfold tree target
  cases m with
  | plain w =>
    change isDestructuring lhs = false at direct
    simp only [validExpressionNode,ExpressionErrors.validAssignment,Supplemental.terminal,
      show (Node.terminal _).symbol = none by rfl,Node.text,Node.span,w,l,direct]
    cases assignmentTargetType cfg.strict (r.browser || opts.legacyCallTargets) lhs <;> rfl
  | compound b w =>
    simp only [validExpressionNode,ExpressionErrors.validAssignment,l]
    cases assignmentTargetType cfg.strict (r.browser || opts.legacyCallTargets) lhs <;> rfl
  | logical k w =>
    rw [logical_target (l := k) w l]
    cases assignmentTargetType cfg.strict (r.browser || opts.legacyCallTargets) lhs <;> rfl

theorem Operator.compile_word (h : Operator kind op) :
    compile r opts op path cfg false = .ok (.word kind.word) := by
  cases h with
  | plain w | logical _ w =>
    change Except.ok (Piece.word (spelling _)) = _
    rw [Node.span,w] <;> rfl
  | @compound token _ _ b w =>
    change (do return ofPart (← Syntax.production r cfg opts.legacyCallTargets .AssignmentOperator
      [.word (spelling token)] false)) = _
    rw [w]
    cases b <;> rfl

theorem Op.translation (kind : Op) (r : Realm) (cfg : Config) (legacy tail : Bool)
    (x y : Syntax.Expr) :
    Syntax.production r cfg legacy .AssignmentExpression
      [.expression x,.word kind.word,.expression y] tail =
      if kind.allowed x.target then .ok (.expression (valueExpr (kind.code x y)))
      else .error .syntaxError := by
  cases kind with
  | logical l => exact binary_translation r cfg legacy tail x y (.store l)
  | plain => rcases x with ⟨_,(_|_|_),_⟩ <;> rfl
  | compound b => rcases x with ⟨_,(_|_|_),_⟩ <;> cases b <;> rfl

private def parts (r : Realm) (opts : Options) (cfg : Config) (path : List Nat)
    (tail : Bool) (ns : List Node) : Syntax.Translation (List Piece) :=
  (Node.foldChildren (compileNode r opts) ns).zipIdx.mapM fun (f,i) => do
    let part ← f (i::path) cfg (Tail.child .AssignmentExpression ns i && tail)
    if NT.AssignmentExpression == .IfStatement then ifArm cfg ns[i]? part else pure part

theorem no_tail (lhs op rhs : Node) (i : Nat) :
    Tail.child .AssignmentExpression [lhs,op,rhs] i = false := by
  simp [Tail.child]
  split <;> rfl

private theorem children (middle : Operator kind op) :
    parts r opts cfg path tail [lhs,op,rhs] =
      (do
        let a ← compile r opts lhs (0::path) cfg false
        let b ← compile r opts rhs (2::path) cfg false
        return [a,.word kind.word,b]) := by
  have h := middle.compile_word (r := r) (opts := opts) (cfg := cfg) (path := 1::path)
  unfold compile at *
  simp only [parts,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil,
    Nat.reduceAdd,no_tail,Bool.and_false,Bool.false_and,h,bind_assoc,pure_bind,show (NT.AssignmentExpression == .IfStatement) = false from rfl,Bool.false_eq_true,ite_false]
  rfl

theorem invalid (form : Form lhs op rhs kind) (direct : Direct lhs kind)
    (bad : kind.allowed (target r opts cfg lhs) = false) :
    compile r opts (tree span ρ lhs op rhs) path cfg tail = .error .syntaxError := by
  have guard := (form.guard (span := span) (ρ := ρ) (cfg := cfg) (r := r) (opts := opts) direct).trans bad
  unfold tree at guard
  conv => lhs; unfold compile tree; rw [Node.fold]; delta compileNode; rw [guard]
  rfl

theorem compiled (form : Form lhs op rhs kind) (direct : Direct lhs kind)
    (left : compile r opts lhs (0::path) cfg false = .ok (.expr x))
    (right : compile r opts rhs (2::path) cfg false = .ok (.expr y)) :
    compile r opts (tree span ρ lhs op rhs) path cfg tail =
      if kind.allowed (target r opts cfg lhs) && kind.allowed x.target then
        .ok (.expr (valueExpr (kind.code x y))) else .error .syntaxError := by
  cases ok : kind.allowed (target r opts cfg lhs) with
  | false => exact invalid form direct ok
  | true =>
    have ps : parts r opts cfg path tail [lhs,op,rhs] = .ok [.expr x,.word kind.word,.expr y] := by
      rw [children form.middle,left,right]; rfl
    have node : compile r opts (tree span ρ lhs op rhs) path cfg tail =
        (do return ofPart (← Syntax.production r cfg opts.legacyCallTargets .AssignmentExpression
          [.expression x,.word kind.word,.expression y] tail)) := by
      have guard := (form.guard (span := span) (ρ := ρ) (cfg := cfg) (r := r) (opts := opts) direct).trans ok
      unfold tree at guard
      conv =>
        lhs; unfold compile tree; rw [Node.fold]; delta compileNode; rw [guard]; whnf; arg 2
        change parts r opts cfg path tail [lhs,op,rhs]
        rw [ps]
      rfl
    rw [node,Op.translation,Bool.true_and]
    split <;> rfl

end Ecma262.Runtime.AssignmentAudit
