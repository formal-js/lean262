module

public import Ecma262.Runtime.ExpressionCoverage.Binary.Grammar

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Binary
open Grammar ScriptSyntax LoopAudit
open SyntaxCoverage (binaryLevels dispatch)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {ctx : Context} {k : NT} {ts : Grammar.Stream} {ρ : Env} {xs : List Node}
  {path : List Nat} {tail : Bool} {parts : List Piece} {v : List Nat}
  {x y z : Syntax.Expr}

inductive Parts : List Piece → Prop
  | one : Parts [.expr a]
  | privateName : Parts [.part (.name p true),.word op,.expr b]
  | three : Parts [.expr a,.word op,.expr b]
  | five : Parts [.expr a,.word q,.expr b,.word colon,.expr d]

theorem compile_expr (m : k ∈ binaryLevels)
    (seq : pieces ctx.realm ctx.opts k xs path ctx.cfg tail = .ok parts)
    (shape : Parts parts) :
    compile ctx.realm ctx.opts (.production k ts ρ xs) path ctx.cfg tail =
      dispatch ctx.realm ctx.cfg ctx.opts tail k parts := by
  simp only [binaryLevels,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    conv =>
      lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
      change pieces ctx.realm ctx.opts _ xs path ctx.cfg tail
      rw [seq]
    cases shape <;> rfl

def noneOf (_ctx : Context) (node : Node) :=
  ∀ a b, ExpressionErrors.shape a b node = {}

theorem composite {a b d : Node} (m : k ∈ binaryLevels)
    (arity : xs = [a,b,d] ∨ ∃ u v, xs = [a,b,d,u,v]) : noneOf ctx (.production k ts ρ xs) := by
  intro strict web
  simp only [binaryLevels,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases arity with rfl|⟨_,_,rfl⟩ <;> rfl

theorem plain {n : Node} (empty : noneOf ctx n) (code : IR.Code) :
    Metadata ctx n {code} := by
  refine ⟨?_,?_,?_⟩
  · rw [assignmentTargetType,empty];rfl
  · rw [empty];rfl
  · rw [isIdentifierRef,empty]

theorem single (m : k ∈ binaryLevels) :
    dispatch ctx.realm ctx.cfg ctx.opts tail k [.expr x] = .ok (.expr x) := by
  simp only [binaryLevels,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem infix_result (m : k ∈ binaryLevels) (known : infixWord v = true) :
    ∃ code, dispatch ctx.realm ctx.cfg ctx.opts tail k [.expr x,.word v,.expr y] =
      .ok (.expr {code}) := by
  have formed : ∃ p, Syntax.infixExpr k x v y = .ok (Syntax.result p) := by
    have ne : (k == NT.AssignmentExpression) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; contradiction
    unfold Syntax.infixExpr
    simp only [ne,Bool.false_eq_true,ite_false]
    unfold infixWord at known
    repeat' first | exact ⟨_,rfl⟩ | split
    simp_all [Option.isSome_iff_exists]
  obtain ⟨p,answer⟩ := formed
  have unfoldInfix : dispatch ctx.realm ctx.cfg ctx.opts tail k [.expr x,.word v,.expr y] =
      (do return ofPart (← Syntax.infixExpr k x v y) : Syntax.Translation Piece) := by
    have eq : Syntax.production ctx.realm ctx.cfg ctx.opts.legacyCallTargets k [.expression x,.word v,.expression y] tail = Syntax.infixExpr k x v y := by
      have general : Syntax.ExprKind.of k = .general := by
        simp only [binaryLevels,List.mem_cons,List.not_mem_nil,or_false] at m
        rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
      exact Syntax.production_infix general
    have matchEq := congrArg (fun q : Syntax.Translation Syntax.Part => do return ofPart (← q)) eq
    simp only [binaryLevels,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact matchEq
  rw [unfoldInfix,answer]
  exact ⟨_,rfl⟩

end Ecma262.Runtime.ExpressionCoverage.Binary
