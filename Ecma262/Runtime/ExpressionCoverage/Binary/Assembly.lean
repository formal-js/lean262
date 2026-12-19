module

public import Ecma262.Runtime.ExpressionCoverage.Binary.Pieces

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Binary
open Grammar ScriptSyntax LoopAudit StatementAudit
open StatementAudit.Bindings (Retained Row)
open SyntaxCoverage (binaryLevels dispatch)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {ctx : Context} {k j : NT} {ts : Grammar.Stream} {ρ : Env} {xs : List Node}
  {path : List Nat} {tail : Bool} {v : List Nat} {x y z : Node} {a b : Syntax.Expr}

/-- CoalesceExpressionHead feeds only the left input of a coalescing
operator. AssignmentTargetType is never asked of that auxiliary head. -/
def Output (ctx : Context) (k : NT) (n : Node) :=
  ∀ path tail, ∃ e, compile ctx.realm ctx.opts n path ctx.cfg tail = .ok (.expr e) ∧
    (k ≠ .CoalesceExpressionHead → Metadata ctx n e)

theorem Output.typed (out : Output ctx k x) (m : k ≠ .CoalesceExpressionHead) :
    Typed ctx x := by
  intro path tail
  obtain ⟨_,ok,info⟩ := out path tail
  exact ⟨_,ok,info m⟩

def Ready (ctx : Context) (x : Node) :=
  ∀ y ∈ x.children, ∀ j ∈ levels, Input ctx j y → Output ctx j y

theorem operand (ok : Valid ctx (.production k ts ρ xs)) (m : k ∈ binaryLevels)
    (ready : Ready ctx (.production k ts ρ xs)) (i : Nat) (pos : xs[i]? = some x)
    (kind : j ∈ levels) (p : Retained ctx.grammar j x) :
    ∃ e, PieceAt ctx k xs path tail i x (.expr e) ∧
      (j ≠ .CoalesceExpressionHead → Metadata ctx x e) := by
  have mem := List.mem_of_getElem? pos
  exact ready x mem j kind ⟨p,valid_child ok m mem⟩ (i::path) (Tail.child k xs i && tail)

theorem one_case (m : k ∈ binaryLevels)
    (guard : ExpressionErrors.chain k = true ∨ k = .CoalesceExpressionHead)
    (piece : PieceAt ctx k [x] path tail 0 x (.expr a)) (operand : Metadata ctx x a) :
    ∃ e, compile ctx.realm ctx.opts (.production k ts ρ [x]) path ctx.cfg tail = .ok (.expr e) ∧
      (k ≠ .CoalesceExpressionHead → Metadata ctx (.production k ts ρ [x]) e) :=
  ⟨_,(compile_expr m (one m piece) .one).trans (single m),
    fun ne => operand.chain (guard.resolve_right ne) (List.mem_append_left _ m)⟩

theorem infix_case (m : k ∈ binaryLevels) (known : infixWord v = true)
    (left : PieceAt ctx k [x,y,z] path tail 0 x (.expr a))
    (op : PieceAt ctx k [x,y,z] path tail 1 y (.word v))
    (right : PieceAt ctx k [x,y,z] path tail 2 z (.expr b)) :
    ∃ e, compile ctx.realm ctx.opts (.production k ts ρ [x,y,z]) path ctx.cfg tail = .ok (.expr e) ∧
      (k ≠ .CoalesceExpressionHead → Metadata ctx (.production k ts ρ [x,y,z]) e) := by
  obtain ⟨eval,eq⟩ := infix_result (ctx := ctx) (tail := tail) (x := a) (y := b) m known
  exact ⟨_,(compile_expr m (three m left op right) .three).trans eq,
    fun _ => plain (composite m (.inl rfl)) eval⟩

theorem private_result (m : k ∈ binaryLevels) (name : JSString) :
    ∃ code, dispatch ctx.realm ctx.cfg ctx.opts tail k
      [.part (.name name true),.word [105,110],.expr b] = .ok (.expr {code}) := by
  simp only [binaryLevels,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩

theorem conditional_result {d : Syntax.Expr} (m : k ∈ binaryLevels) :
    ∃ code, dispatch ctx.realm ctx.cfg ctx.opts tail k
      [.expr a,.word [63],.expr b,.word [58],.expr d] = .ok (.expr {code}) := by
  simp only [binaryLevels,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩

end Ecma262.Runtime.ExpressionCoverage.Binary
