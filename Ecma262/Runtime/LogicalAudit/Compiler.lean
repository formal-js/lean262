module

public import Ecma262.Runtime.LogicalAudit.Grammar
public import Ecma262.Runtime.Script

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LogicalAudit
open Grammar ScriptSyntax

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-- This is the tree fold used by translateBody, at the lexical context,
AST path and tail position chosen by the surrounding production. -/
def compile (r : Realm) (opts : Options) (node : Node) := node.fold (compileNode r opts)

private def pieces (r : Realm) (opts : Options) (nt : NT) (ns : List Node)
    (path : List Nat) (cfg : Config) (tail : Bool) : Syntax.Translation (List Piece) :=
  (Node.foldChildren (compileNode r opts) ns).zipIdx.mapM fun (f,i) => do
    let part ← f (i::path) cfg (Tail.child nt ns i && tail)
    if nt == .IfStatement then ifArm cfg ns[i]? part else pure part

/-- A logical assignment writes after computing its RHS, even in a tail
position. A short-circuit operator or comma may pass the position on. -/
def Binary.tailRight (tail : Bool) : Binary → Bool
  | .store _ => false
  | _ => tail

variable {r : Realm} {opts : Options} {cfg : Config} {tail : Bool} {path : List Nat}
  {lhs rhs test yes no : Node} {op ts q s : Stream} {ρ : Env}
  {x y z : Syntax.Expr} {b : Binary}

private theorem twoPieces
    (left : compile r opts lhs (0::path) cfg false = .ok (.expr x))
    (right : compile r opts rhs (2::path) cfg (b.tailRight tail) = .ok (.expr y)) :
    pieces r opts b.goal [lhs,.terminal op,rhs] path cfg tail =
      .ok [.expr x,.word (spelling op),.expr y] := by
  unfold compile at left right
  rcases b with (_|_|_)|l|_
  all_goals
    cases tail <;> simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,
      List.mapM_cons,List.mapM_nil] <;> erw [left,right] <;> rfl

private theorem threePieces
    (first : compile r opts test (0::path) cfg false = .ok (.expr x))
    (second : compile r opts yes (2::path) cfg tail = .ok (.expr y))
    (third : compile r opts no (4::path) cfg tail = .ok (.expr z)) :
    pieces r opts .ConditionalExpression [test,.terminal q,yes,.terminal s,no] path cfg tail =
      .ok [.expr x,.word (spelling q),.expr y,.word (spelling s),.expr z] := by
  unfold compile at first second third
  cases tail <;> simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,
    List.mapM_cons,List.mapM_nil] <;> erw [first,second,third] <;> rfl

private theorem binaryNode
    (guard : validExpressionNode cfg.strict cfg.moduleGoal (r.browser || opts.legacyCallTargets)
      (.production b.goal ts ρ [lhs,.terminal op,rhs]) = true)
    (ps : pieces r opts b.goal [lhs,.terminal op,rhs] path cfg tail =
      .ok [.expr x,.word (spelling op),.expr y]) :
    compile r opts (.production b.goal ts ρ [lhs,.terminal op,rhs]) path cfg tail =
    (do return ofPart (← Syntax.production r cfg opts.legacyCallTargets b.goal
        [.expression x,.word (spelling op),.expression y] tail)) := by
  rcases b with (_|_|_)|l|_
  case store =>
    conv =>
      lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [guard]; whnf; arg 2
      change pieces r opts (Binary.store l).goal [lhs,.terminal op,rhs] path cfg tail
      rw [ps]
    rfl
  all_goals
    conv =>
      lhs; whnf; arg 2
      change pieces r opts _ [lhs,.terminal op,rhs] path cfg tail
      rw [ps]
    rfl

/-- The local early-error check at a logical assignment depends only on
the target. In particular a legacy call target cannot reach Evaluation. -/
theorem invalid_target {l : Logical}
    (word : spelling op = (Binary.store l).text)
    (left : lhs.symbol = some .LeftHandSideExpression)
    (bad : assignmentTargetType cfg.strict (r.browser || opts.legacyCallTargets) lhs ≠ .simple) :
    compile r opts (.production .AssignmentExpression ts ρ [lhs,.terminal op,rhs]) path cfg tail =
      .error .syntaxError := by
  have guard := logical_target (ts := ts) (ρ := ρ) (rhs := rhs) word left
    cfg.strict cfg.moduleGoal (r.browser || opts.legacyCallTargets)
  rw [show (assignmentTargetType cfg.strict (r.browser || opts.legacyCallTargets) lhs == .simple)
      = false by exact beq_eq_false_iff_ne.mpr bad] at guard
  conv => lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [guard]
  rfl

/-- Only the chosen branch runs. Both must translate even when the
left operand is known to short-circuit. -/
theorem compile_binary
    (word : spelling op = b.text)
    (valid : validExpressionNode cfg.strict cfg.moduleGoal (r.browser || opts.legacyCallTargets)
      (.production b.goal ts ρ [lhs,.terminal op,rhs]) = true)
    (left : compile r opts lhs (0::path) cfg false = .ok (.expr x))
    (right : compile r opts rhs (2::path) cfg (b.tailRight tail) = .ok (.expr y)) :
    compile r opts (.production b.goal ts ρ [lhs,.terminal op,rhs]) path cfg tail =
      if b.allowed x then .ok (.expr (valueExpr (b.code x y)))
      else .error .syntaxError := by
  rw [binaryNode valid (twoPieces left right),word,binary_translation]
  split <;> rfl

theorem compile_conditional
    (qm : spelling q = [63]) (colon : spelling s = [58])
    (first : compile r opts test (0::path) cfg false = .ok (.expr x))
    (second : compile r opts yes (2::path) cfg tail = .ok (.expr y))
    (third : compile r opts no (4::path) cfg tail = .ok (.expr z)) :
    compile r opts (.production .ConditionalExpression ts ρ [test,.terminal q,yes,.terminal s,no])
      path cfg tail = .ok (.expr (valueExpr (.conditional x.code y.code z.code))) := by
  have ps := threePieces (q := q) (s := s) first second third
  conv =>
    lhs; whnf; arg 2
    change pieces r opts .ConditionalExpression [test,.terminal q,yes,.terminal s,no] path cfg tail
    rw [ps,qm,colon]
  rfl

/-- Failure of a child during translation is different from an untaken
branch failing at runtime. The compiler must still reject that source. -/
theorem reject_right {failure : Syntax.Gap}
    (valid : validExpressionNode cfg.strict cfg.moduleGoal (r.browser || opts.legacyCallTargets)
      (.production b.goal ts ρ [lhs,.terminal op,rhs]) = true)
    (left : compile r opts lhs (0::path) cfg false = .ok (.expr x))
    (right : compile r opts rhs (2::path) cfg (b.tailRight tail) = .error failure) :
    compile r opts (.production b.goal ts ρ [lhs,.terminal op,rhs]) path cfg tail =
      .error failure := by
  have ps : pieces r opts b.goal [lhs,.terminal op,rhs] path cfg tail = .error failure := by
    unfold compile at left right
    rcases b with (_|_|_)|l|_
    all_goals
      cases tail <;> simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,
        List.mapM_cons,List.mapM_nil] <;> erw [left,right] <;> rfl
  rcases b with (_|_|_)|l|_
  all_goals
    conv =>
      lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [valid]; whnf; arg 2
      change pieces r opts _ [lhs,.terminal op,rhs] path cfg tail
      rw [ps]


def chainLevels : List NT :=
  [.Expression,.AssignmentExpression,.ConditionalExpression,.ShortCircuitExpression,
   .CoalesceExpressionHead,.LogicalORExpression,.LogicalANDExpression,.BitwiseORExpression,
   .BitwiseXORExpression,.BitwiseANDExpression,.EqualityExpression,.RelationalExpression,
   .ShiftExpression,.AdditiveExpression,.MultiplicativeExpression,.ExponentiationExpression,
   .UnaryExpression,.UpdateExpression,.LeftHandSideExpression,.NewExpression,
   .MemberExpression,.PrimaryExpression]

/-- A coalescing head is always a left operand. All other listed
single-child productions can relay a tail position. -/
theorem chain_tail {nt : NT} (level : nt ∈ chainLevels) (child : Node) :
    Tail.child nt [child] 0 = (nt != .CoalesceExpressionHead) := by
  simp only [chainLevels,List.mem_cons,List.not_mem_nil,or_false] at level
  repeat' first | (rcases level with rfl | level) | subst nt | rfl

/-- All expression metadata passes unchanged. This includes a binding
reference on the left, and an anonymous function on the right. -/
theorem compile_chain {nt : NT} {child : Node} (level : nt ∈ chainLevels)
    (first : compile r opts child (0::path) cfg (tail && nt != .CoalesceExpressionHead) =
      .ok (.expr x)) :
    compile r opts (.production nt ts ρ [child]) path cfg tail = .ok (.expr x) := by
  have other : (nt == .IfStatement) = false := by
    simp only [chainLevels,List.mem_cons,List.not_mem_nil,or_false] at level
    repeat' first | (rcases level with rfl | level) | subst nt | rfl
  have ps : pieces r opts nt [child] path cfg tail = .ok [.expr x] := by
    rw [Bool.and_comm] at first
    unfold compile at first
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,
      List.mapM_cons,List.mapM_nil,chain_tail level,first,other]
    rfl
  simp only [chainLevels,List.mem_cons,List.not_mem_nil,or_false] at level
  repeat' first | (rcases level with rfl | level) | subst nt
  all_goals
    try
      conv =>
        lhs; whnf; arg 2
        change pieces r opts _ [child] path cfg tail
        rw [ps]
      rfl
  have valid : validExpressionNode cfg.strict cfg.moduleGoal (r.browser || opts.legacyCallTargets)
      (.production .UpdateExpression ts ρ [child]) = true := by cases child <;> rfl
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [valid]; whnf; arg 2
    change pieces r opts .UpdateExpression [child] path cfg tail
    rw [ps]
  rfl

end Ecma262.Runtime.LogicalAudit
