module

public import Ecma262.Runtime.DeclarationAudit.Static

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DeclarationAudit
open Grammar ScriptSyntax

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- Declaration operands are never in tail position. Keep the path on
every child, including terminals, for expression and template identity. -/
def compile (r : Realm) (opts : Options) (cfg : Config) (path : List Nat) (node : Node) :=
  node.fold (compileNode r opts) path cfg false

def childrenAt (r : Realm) (opts : Options) (cfg : Config) (path : List Nat) (index : Nat)
    (nodes : List Node) : Syntax.Translation (List Piece) :=
  ((Node.foldChildren (compileNode r opts) nodes).zipIdx index).mapM fun (f,i) =>
    Bind.bind (f (i::path) cfg false) (fun part => pure part)

variable {r : Realm} {opts : Options} {cfg : Config} {path : List Nat} {node : Node}
  {index : Nat} {nodes : List Node} {piece : Piece} {parts : List Piece}
  {ts : Stream} {ρ : Env}

theorem children_nil : childrenAt r opts cfg path index [] = .ok [] := rfl

theorem children_cons (first : compile r opts cfg (index::path) node = .ok piece)
    (rest : childrenAt r opts cfg path (index+1) nodes = .ok parts) :
    childrenAt r opts cfg path index (node::nodes) = .ok (piece::parts) := by
  unfold compile at first
  unfold childrenAt at rest ⊢
  rw [Node.foldChildren,List.zipIdx_cons,List.mapM_cons]
  simp only [first,rest]
  rfl

theorem terminal : compile r opts cfg path (.terminal ts) = .ok (.word (spelling ts)) := rfl

def localCheck (r : Realm) (opts : Options) (cfg : Config) (node : Node) :=
  validStatementNode {cfg with annexB := cfg.annexB || r.browser}
    (r.browser || opts.legacyCallTargets) (r.browser || opts.legacyCatchVar) node

private def actual (r : Realm) (opts : Options) (cfg : Config) (path : List Nat)
    (nt : NT) (nodes : List Node) : Syntax.Translation (List Piece) :=
  (Node.foldChildren (compileNode r opts) nodes).zipIdx.mapM fun (f,i) => do
    let part ← f (i::path) cfg (Tail.child nt nodes i && false)
    if nt == .IfStatement then ifArm cfg nodes[i]? part else pure part

private theorem child_inputs {nt : NT} (other : (nt == .IfStatement) = false)
    (ps : childrenAt r opts cfg path 0 nodes = .ok parts) :
    actual r opts cfg path nt nodes = .ok parts := by
  unfold actual
  simp only [other,Bool.false_eq_true,ite_false,Bool.and_false,Bool.false_and]
  exact ps

def levels : List NT :=
  [.LexicalDeclaration,.UsingDeclaration,.AwaitUsingDeclaration,.LetOrConst,
   .AwaitUsingDeclarationHead,.BindingList,.LexicalBinding,.Initializer,
   .VariableStatement,.VariableDeclarationList,.VariableDeclaration]

theorem compile_node {nt : NT} (level : nt ∈ levels)
    (valid : localCheck r opts cfg (.production nt ts ρ nodes) = .ok ())
    (ps : childrenAt r opts cfg path 0 nodes = .ok parts) :
    compile r opts cfg path (.production nt ts ρ nodes) =
      ScriptSyntax.production r cfg opts nt parts := by
  simp only [levels,List.mem_cons,List.not_mem_nil,or_false] at level
  have other : (nt == .IfStatement) = false := by
    repeat' first | (rcases level with rfl | level) | subst nt | rfl
  have checked := child_inputs other ps
  unfold localCheck at valid
  repeat' first | (rcases level with rfl | level) | subst nt
  all_goals
    conv =>
      lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [valid]; whnf; arg 2
      change actual r opts cfg path _ nodes
      rw [checked]
    rfl

theorem reject_node {nt : NT} (level : nt ∈ levels)
    (bad : localCheck r opts cfg (.production nt ts ρ nodes) = .error .syntaxError) :
    compile r opts cfg path (.production nt ts ρ nodes) = .error .syntaxError := by
  simp only [levels,List.mem_cons,List.not_mem_nil,or_false] at level
  unfold localCheck at bad
  repeat' first | (rcases level with rfl | level) | subst nt
  all_goals
    conv => lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [stmtGuard_of_error bad,bad]
    rfl

theorem compile_head (shape : Head k node) :
    compile r opts cfg path node = .ok (.word (keyword k)) := by
  cases shape
  case resource word => rw [terminal,word]; rfl
  case letHead word | constHead word =>
    rw [compile_node (by decide) rfl (children_cons terminal children_nil),word]
    rfl
  case asyncResource _ u =>
    rw [compile_node (by decide) rfl (children_cons terminal (children_cons terminal children_nil)),u]
    rfl

theorem compile_id {name : JSString}
    (valid : validIdentifier (cfg.strict || cfg.moduleGoal) cfg.moduleGoal
      (.production .BindingIdentifier ts ρ nodes) = true)
    (innerValid : validIdentifier cfg.strict cfg.moduleGoal
      (.production .BindingIdentifier ts ρ nodes) = true)
    (decoded : identifierStringValue (.production .BindingIdentifier ts ρ nodes) = some name) :
    compile r opts cfg path (.production .BindingIdentifier ts ρ nodes) = .ok (.name name) := by
  have checked : localCheck r opts cfg (.production .BindingIdentifier ts ρ nodes) = .ok () := by
    rw [Bool.or_comm] at valid
    simp only [localCheck,validStatementNode,Node.symbol,valid]
    rfl
  unfold localCheck at checked
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [checked]
  change (show Syntax.Translation Piece from do
    unless validIdentifier cfg.strict cfg.moduleGoal (.production .BindingIdentifier ts ρ nodes) do
      throw Syntax.Gap.syntaxError
    let some n := identifierStringValue (.production .BindingIdentifier ts ρ nodes)
      | throw Syntax.Gap.stringLimit
    return Piece.name n) = _
  rw [innerValid,decoded]
  rfl

theorem compile_initializer {x : Syntax.Expr} {eq : Stream}
    (rhs : compile r opts cfg (1::path) node = .ok (.expr x)) :
    compile r opts cfg path (.production .Initializer ts ρ [.terminal eq,node]) =
      .ok (.expr x) := by
  rw [compile_node (by decide) rfl (children_cons terminal (children_cons rhs children_nil))]
  rfl

end Ecma262.Runtime.DeclarationAudit
