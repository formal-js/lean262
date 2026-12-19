module

public import Ecma262.Runtime.Script
public import Ecma262.Runtime.DestructuringAudit.Array

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DestructuringAudit
open Grammar ScriptSyntax
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

def symbols : List NT :=
  [.BindingPattern,.ObjectBindingPattern,.ArrayBindingPattern,.BindingRestProperty,
   .BindingPropertyList,.BindingElementList,.BindingElisionElement,.BindingProperty,
   .BindingElement,.SingleNameBinding,.BindingRestElement,.AssignmentPattern,
   .ObjectAssignmentPattern,.ArrayAssignmentPattern,.AssignmentRestProperty,
   .AssignmentPropertyList,.AssignmentElementList,.AssignmentElisionElement,
   .AssignmentProperty,.AssignmentElement,.AssignmentRestElement,.DestructuringAssignmentTarget]

theorem handled : ∀ nt ∈ symbols, Destructuring.handles nt = true := by
  simp only [symbols,List.forall_mem_cons,List.not_mem_nil]
  repeat' first | exact rfl | constructor
  exact fun _ h => h.elim

def children (r : Realm) (opts : Options) (cfg : Config) (path : List Nat)
    (nt : NT) (tail : Bool) (ns : List Node) : Syntax.Translation (List Piece) :=
  (Node.foldChildren (compileNode r opts) ns).zipIdx.mapM fun (f,i) =>
    f (i::path) cfg (Tail.child nt ns i && tail) >>= fun part => pure part

def compile (r : Realm) (cfg : Config) (nt : NT) (xs : List Piece) : Syntax.Translation Piece := do
  return .pattern (← Destructuring.production cfg nt (← xs.mapM asPattern))

private def afterChildren (r : Realm) (cfg : Config) (nt : NT)
    (xs : List Piece) : Syntax.Translation Piece :=
  match xs with
  | [.expr _,.template ..] => compile r cfg nt xs
  | _ => compile r cfg nt xs

variable {r : Realm} {opts : Options} {cfg : Config} {ts : Stream} {ρ : Env}
    {path : List Nat} {tail : Bool} {ns : List Node} {xs : List Piece}

private theorem after_eq (nt : NT) : afterChildren r cfg nt xs = compile r cfg nt xs := by
  unfold afterChildren
  split <;> rfl

/-- Correspondence with the actual script compiler, including the
validExpressionNode guard and conversion from ScriptSyntax.Piece.
Each child is translated at its compiler-selected path and tail flag. -/
theorem compile_at :
    ∀ nt ∈ symbols, children r opts cfg path nt tail ns = .ok xs →
    validExpressionNode cfg.strict cfg.moduleGoal (r.browser || opts.legacyCallTargets)
      (.production nt ts ρ ns) = true →
    (Node.production nt ts ρ ns).fold (compileNode r opts) path cfg tail =
      compile r cfg nt xs := by
  simp only [symbols,List.forall_mem_cons,List.not_mem_nil]
  repeat' constructor
  all_goals
    first
    | exact fun _ h => h.elim
    | intro found valid
      conv => lhs; rw [Node.fold]; unfold compileNode; rw [valid]
      conv => lhs; whnf; pattern List.mapM _ _; tactic => exact found
      rfl

def piece : PatternPiece → Piece
  | .part (.word w) => .word w
  | .part (.expression x) => .expr x
  | .part (.name n false) => .name n
  | .part p => .part p
  | p => .pattern p

theorem asPattern_piece (p : PatternPiece) : asPattern (piece p) = .ok p := by
  cases p <;> first | rfl | skip
  rename_i a
  cases a <;> first | rfl | skip
  rename_i b
  cases b <;> rfl

theorem convert (parts : List PatternPiece) :
    (parts.map piece).mapM asPattern = .ok parts := by
  induction parts with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,List.mapM_cons,asPattern_piece,ih]
    rfl

theorem compiled {nt : NT} (mem : nt ∈ symbols) (parts : List PatternPiece)
    (found : children r opts cfg path nt tail ns = .ok (parts.map piece))
    (valid : validExpressionNode cfg.strict cfg.moduleGoal (r.browser || opts.legacyCallTargets)
      (.production nt ts ρ ns) = true)
    (action : Destructuring.production cfg nt parts = .ok answer) :
    (Node.production nt ts ρ ns).fold (compileNode r opts) path cfg tail =
      .ok (.pattern answer) := by
  rw [compile_at nt mem found valid,compile,convert]
  change (do let p ← Destructuring.production cfg nt parts
             pure (Piece.pattern p)) = _
  rw [action]; rfl

theorem reject {nt : NT}
    (invalid : validExpressionNode cfg.strict cfg.moduleGoal (r.browser || opts.legacyCallTargets)
      (.production nt ts ρ ns) = false) :
    (Node.production nt ts ρ ns).fold (compileNode r opts) path cfg tail =
      .error .syntaxError := by
  rw [Node.fold]
  unfold compileNode
  rw [exprGuard_of_invalid invalid,invalid]
  rfl

theorem assignment_bridge {p : IR.Pattern} {rhs : Syntax.Expr}
    (found : children r opts cfg path .AssignmentExpression tail ns =
      .ok [.pattern (.assignment p),.word [61],.expr rhs])
    (valid : validExpressionNode cfg.strict cfg.moduleGoal (r.browser || opts.legacyCallTargets)
      (.production .AssignmentExpression ts ρ ns) = true) :
    (Node.production .AssignmentExpression ts ρ ns).fold (compileNode r opts) path cfg tail =
      .ok (.expr {code := .destructure p rhs.code}) := by
  conv => lhs; rw [Node.fold]; unfold compileNode; rw [valid]
  conv => lhs; whnf; pattern List.mapM _ _; tactic => exact found
  rfl

end Ecma262.Runtime.DestructuringAudit
