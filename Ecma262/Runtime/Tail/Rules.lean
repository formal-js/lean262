module

public import Ecma262.Runtime.Tail.Positions

@[expose] public section

namespace Ecma262.Runtime.Tail
open Grammar AnnexC

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {x y : Node} {ts us vs a b c d e : Stream} {ρ σ τ : Env}
  {xs ys : List Node} {path : List Nat} {nt : NT} {i : Nat}

theorem step (h : xs[i]? = some y) :
    hasCallInTailPosition (.production nt ts ρ xs) (i::path) =
      (child nt xs i && hasCallInTailPosition y path) := by
  simp [hasCallInTailPosition,h,Node.symbol,Node.children,Option.any]

theorem prior_statement (first last : Node) :
    hasCallInTailPosition (.production .StatementList ts ρ [first,last]) (0::path) =
      hasCallInTailPosition first path := rfl

theorem next_statement (first last : Node) :
    hasCallInTailPosition (.production .StatementList ts ρ [first,last]) (1::path) =
      (!containsUsing first && hasCallInTailPosition last path) := by
  rw [step (y := last) rfl]
  rfl

theorem after_resource (first last : Node) (yes : containsUsing first = true) :
    hasCallInTailPosition (.production .StatementList ts ρ [first,last]) (1::path) = false := by
  rw [next_statement,yes]; rfl

/-- The draft's numbered ForStatement algorithm descends into Statement
for all three header productions. The note about using on the same
ForStatement would instead rule out some of these occurrences. -/
theorem for_statement (h : xs[i]? = some (.production .Statement us σ ys)) :
    hasCallInTailPosition (.production .ForStatement ts ρ xs) (i::path) =
      hasCallInTailPosition (.production .Statement us σ ys) path := by
  rw [step h]
  simp [child,h,Node.symbol]

theorem resource_header (body : Node) :
    let binding := Node.production .LexicalDeclaration vs τ
      [.production .UsingDeclaration vs τ [.terminal e,.production .BindingList vs τ xs,.terminal c]]
    containsUsing binding = true ∧
      hasCallInTailPosition (.production .ForStatement ts ρ [.terminal a,.terminal b,binding,
        .terminal c,.terminal d,.production .Statement us σ [body]]) (5::path) =
      hasCallInTailPosition (.production .Statement us σ [body]) path :=
  ⟨rfl,rfl⟩

theorem protected_block (body handler : Node) :
    hasCallInTailPosition (.production .TryStatement ts ρ [.terminal a,body,handler]) (1::path) = false ∧
    hasCallInTailPosition (.production .TryStatement ts ρ [.terminal a,body,handler]) (2::path) =
      hasCallInTailPosition handler path := ⟨rfl,rfl⟩

theorem finally_only (body handler finalizer : Node) :
    let t := Node.production .TryStatement ts ρ [.terminal a,body,handler,finalizer]
    hasCallInTailPosition t (1::path) = false ∧ hasCallInTailPosition t (2::path) = false ∧
      hasCallInTailPosition t (3::path) = hasCallInTailPosition finalizer path :=
  ⟨rfl,rfl,rfl⟩

theorem conditional (test left right : Node) :
    let t := Node.production .ConditionalExpression ts ρ [test,.terminal a,left,.terminal b,right]
    hasCallInTailPosition t (0::path) = false ∧
    hasCallInTailPosition t (2::path) = hasCallInTailPosition left path ∧
    hasCallInTailPosition t (4::path) = hasCallInTailPosition right path :=
  ⟨rfl,rfl,rfl⟩

theorem last_operand (first last : Node)
    (kind : nt ∈ [.Expression,.LogicalANDExpression,.LogicalORExpression,.CoalesceExpression]) :
    let t := Node.production nt ts ρ [first,.terminal a,last]
    hasCallInTailPosition t (0::path) = false ∧
    hasCallInTailPosition t (2::path) = hasCallInTailPosition last path := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩

theorem call_arguments (fn : Node) :
    hasCallInTailPosition (.production .CallExpression ts ρ [fn,.production .Arguments us σ xs])
      (1::path) = false := rfl

theorem optional (head chain : Node) :
    let t := Node.production .OptionalExpression ts ρ [head,chain]
    hasCallInTailPosition t (0::path) = false ∧
    hasCallInTailPosition t (1::path) = hasCallInTailPosition chain path := ⟨rfl,rfl⟩

end Ecma262.Runtime.Tail
