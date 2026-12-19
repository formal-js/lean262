module

public import Ecma262.Runtime.ParameterAudit.Grammar
public import Ecma262.Runtime.DeclarationAudit.Identifier
public import Ecma262.Grammar.SourceCode
public import Ecma262.Runtime.DestructuringAudit.Compiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ParameterAudit
open Grammar ScriptSyntax
open DeclarationAudit (compile childrenAt children_cons children_nil terminal)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r : Realm} {opts : Options} {cfg : Config} {path : List Nat}
    {ts : Stream} {ρ : Env} {xs : List Node} {nt : NT} {f : Frame}
    {ps : List Parameter} {answer : Syntax.Translation (List Piece)}

private def worker (r : Realm) (opts : Options) (cfg : Config) (path : List Nat)
    (nt : NT) (xs : List Node) : Syntax.Translation (List Piece) :=
  (Node.foldChildren (compileNode r opts) xs).zipIdx.mapM fun (g,i) => do
    let part ← g (i::path) cfg (Tail.child nt xs i && false)
    if nt == .IfStatement then ifArm cfg xs[i]? part else pure part

private theorem worker_eq (noIf : (nt == .IfStatement) = false)
    (h : childrenAt r opts cfg path 0 xs = answer) :
    worker r opts cfg path nt xs = answer := by
  unfold worker
  simp only [noIf,Bool.false_eq_true,ite_false,Bool.and_false]
  exact h

/-- Evaluate each direct child at the position used by the actual
compiler. This equality includes abrupt propagation from an inner
parameter list, for example through UniqueFormalParameters. -/
theorem compile_node (goal : nt ∈ roots) (h : childrenAt r opts cfg path 0 xs = answer) :
    compile r opts cfg path (.production nt ts ρ xs) =
      answer >>= parameterProduction cfg.strict nt := by
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at goal
  have other : (nt == .IfStatement) = false := by
    rcases goal with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have eq := worker_eq other h
  rcases goal with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    conv =>
      lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
      change worker r opts cfg path _ xs
      rw [eq]
    cases answer <;> rfl

theorem compile_arrow (tag : nt = .BindingIdentifier ∨ nt = .ArrowFormalParameters)
    (h : childrenAt r opts cfg path 0 [f.node nt] = answer) :
    compile r opts cfg path (.production .ArrowParameters ts ρ [f.node nt]) =
      answer >>= parameterProduction cfg.strict .ArrowParameters := by
  have eq := worker_eq (nt := .ArrowParameters) rfl h
  rcases tag with rfl|rfl
  all_goals
    conv =>
      lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
      change worker r opts cfg path _ [f.node _]
      rw [eq]
    cases answer <;> rfl

theorem child_error {i : Nat} {node : Node}
    (err : compile r opts cfg (i::path) node = .error .syntaxError) :
    childrenAt r opts cfg path i (node :: xs) = .error .syntaxError := by
  unfold compile at err
  unfold childrenAt
  rw [Node.foldChildren,List.zipIdx_cons,List.mapM_cons]
  simp only [err]; rfl

theorem tail_error {i : Nat} {node : Node} {part : Piece}
    (ok : compile r opts cfg (i::path) node = .ok part)
    (err : childrenAt r opts cfg path (i+1) xs = .error .syntaxError) :
    childrenAt r opts cfg path i (node :: xs) = .error .syntaxError := by
  unfold compile at ok
  unfold childrenAt at err ⊢
  rw [Node.foldChildren,List.zipIdx_cons,List.mapM_cons]
  simp only [ok,err]; rfl

def allAt (path : List Nat) : Nat → List (List Nat → Prop) → Prop
  | _,[] => True
  | i,x :: xs => x (i::path) ∧ allAt path (i+1) xs

/-- The proof boundary is the three kinds of operands belonging to
other algorithms. Stop at the operand, including any nested function
in its initializer. Its translation is needed only at its own path. -/
def inputs (r : Realm) (opts : Options) (cfg : Config) (path : List Nat) (tree : Node) : Prop :=
  tree.fold (α := List Nat → Prop) (fun node children path =>
    match node with
    | .production .BindingIdentifier .. =>
      ∃ n, boundNames node = .ok [n] ∧ compile r opts cfg path node = .ok (.name n)
    | .production .BindingPattern .. =>
      ∃ p, boundNames node = .ok p.names ∧ compile r opts cfg path node = .ok (.pattern (.binding p))
    | .production .Initializer .. => ∃ e, compile r opts cfg path node = .ok (.expr e)
    | _ => allAt path 0 children) path

theorem identifier_input {src : Config} {rest : Stream} {body : List Atom}
    (d : Derivation src (productions src) ρ body (ts ++ rest) rest)
    (valid : validIdentifier (cfg.strict || cfg.moduleGoal) cfg.moduleGoal
      (.production .BindingIdentifier ts ρ d.forest) = true)
    (bound : boundNames (.production .BindingIdentifier ts ρ d.forest) = .ok [name]) :
    inputs r opts cfg path (.production .BindingIdentifier ts ρ d.forest) :=
  ⟨_,bound,DeclarationAudit.declaration_identifier d valid bound⟩

end Ecma262.Runtime.ParameterAudit
