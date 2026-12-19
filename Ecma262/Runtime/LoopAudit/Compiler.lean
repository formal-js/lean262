module

public import Ecma262.Runtime.LoopAudit.Grammar
public import Ecma262.Runtime.Script

@[expose] public section

namespace Ecma262.Runtime.LoopAudit
open Grammar ScriptSyntax

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def compile (r : Realm) (opts : Options) (node : Node) := node.fold (compileNode r opts)

def pieces (r : Realm) (opts : Options) (nt : NT) (ns : List Node)
    (path : List Nat) (cfg : Config) (tail : Bool) : Syntax.Translation (List Piece) :=
  (Node.foldChildren (compileNode r opts) ns).zipIdx.mapM fun (f,i) => do
    let part ← f (i::path) cfg (Tail.child nt ns i && tail)
    if nt == .IfStatement then ifArm cfg ns[i]? part else pure part

def accepted (r : Realm) (opts : Options) (cfg : Config) (node : Node) :=
  validStatementNode {cfg with annexB := cfg.annexB || r.browser}
    (r.browser || opts.legacyCallTargets) (r.browser || opts.legacyCatchVar) node

variable {r : Realm} {cfg : Config} {opts : Options} {path : List Nat} {tail : Bool}
    {ns : List Node} {ts : Stream} {ρ : Env} {nt : NT}
    {kw : List Nat} {ps : List Piece} {test : Syntax.Expr} {s : ScriptBody}

def StandardLoop (nt : NT) : Prop :=
  nt = .WhileStatement ∨ nt = .DoWhileStatement ∨ nt = .ForStatement

/-- At any path, all fresh compiler decisions at a standard loop reduce
to the statement checks and assembly of the actual indexed child results. -/
theorem compile_loop (kind : StandardLoop nt)
    (valid : accepted r opts cfg (.production nt ts ρ ns) = .ok ())
    (parts : pieces r opts nt ns path cfg tail = .ok (.word kw :: ps)) :
    compile r opts (.production nt ts ρ ns) path cfg tail =
      ScriptSyntax.production r cfg opts nt (.word kw :: ps) := by
  unfold accepted at valid
  rcases kind with rfl|rfl|rfl
  all_goals
    conv =>
      lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [valid]; whnf; arg 2
      change pieces r opts _ ns path cfg tail
      rw [parts]
    rfl

theorem compile_error (kind : StandardLoop nt)
    (invalid : accepted r opts cfg (.production nt ts ρ ns) = .error .syntaxError) :
    compile r opts (.production nt ts ρ ns) path cfg tail = .error .syntaxError := by
  unfold accepted at invalid
  rcases kind with rfl|rfl|rfl
  all_goals
    conv => lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [invalid]
    rfl

theorem compile_while
    (valid : accepted r opts cfg (.production .WhileStatement ts ρ ns) = .ok ())
    (parts : pieces r opts .WhileStatement ns path cfg tail =
      .ok [.word [119,104,105,108,101],.word [40],.expr test,.word [41],.body s]) :
    compile r opts (.production .WhileStatement ts ρ ns) path cfg tail =
      .ok (.body (loopBody (.while test.code s.code) s.variables)) := by
  rw [compile_loop (.inl rfl) valid parts]
  rfl

theorem compile_do
    (valid : accepted r opts cfg (.production .DoWhileStatement ts ρ ns) = .ok ())
    (parts : pieces r opts .DoWhileStatement ns path cfg tail =
      .ok [.word [100,111],.body s,.word [119,104,105,108,101],.word [40],.expr test,
        .word [41],.word [59]]) :
    compile r opts (.production .DoWhileStatement ts ρ ns) path cfg tail =
      .ok (.body (loopBody (.doWhile s.code test.code) s.variables)) := by
  rw [compile_loop (.inr (.inl rfl)) valid parts]
  rfl

inductive Initial where
  | expression (init : Option Syntax.Expr)
  | variables (xs : BindingList)
  | lexical (decl : ScriptBody)

def Initial.header : Initial → Header
  | .expression e => .expression e.isSome
  | .variables _ => .variables
  | .lexical _ => .lexical

def Initial.parts : Initial → List Piece
  | .expression e => (e.toList.map Piece.expr) ++ [.word [59]]
  | .variables xs => [.word [118,97,114],.bindings xs,.word [59]]
  | .lexical decl => [.body decl]

def Initial.init (cfg : Config) : Initial → IR.ForInit
  | .expression e => .expression (e.map (·.code))
  | .variables xs => .variables (ScriptSyntax.variables cfg.strict xs).code
  | .lexical d => .lexical (d.lexical.head?.any LexicalName.constant)
      (d.lexical.map LexicalName.name) d.code

def Initial.vars (cfg : Config) : Initial → List IR.VarDecl
  | .variables xs => (ScriptSyntax.variables cfg.strict xs).variables
  | _ => []

def Initial.conflict (s : ScriptBody) : Initial → Bool
  | .lexical d => (d.lexical.map LexicalName.name).any (s.variables.flatMap IR.VarDecl.names).contains
  | _ => false

def forParts (head : Initial) (test inc : Option Syntax.Expr) (s : ScriptBody) : List Piece :=
  [.word [102,111,114],.word [40]] ++ head.parts ++ test.toList.map Piece.expr ++
    [.word [59]] ++ inc.toList.map Piece.expr ++ [.word [41],.body s]

def classic (cfg : Config) (head : Initial) (test inc : Option Syntax.Expr)
    (s : ScriptBody) : ScriptBody :=
  loopBody (.for (head.init cfg) (test.map (·.code)) (inc.map (·.code)) s.code)
    (head.vars cfg ++ s.variables)

theorem compile_for {head : Initial} {check inc : Option Syntax.Expr}
    (valid : accepted r opts cfg (.production .ForStatement ts ρ ns) = .ok ())
    (parts : pieces r opts .ForStatement ns path cfg tail = .ok (forParts head check inc s)) :
    compile r opts (.production .ForStatement ts ρ ns) path cfg tail =
      if head.conflict s then .error .syntaxError
      else .ok (.body (classic cfg head check inc s)) := by
  change pieces _ _ _ _ _ _ _ = .ok (.word [102,111,114] :: .word [40] ::
      (head.parts ++ check.toList.map Piece.expr ++ [.word [59]] ++ inc.toList.map Piece.expr ++
        [.word [41],.body s])) at parts
  rw [compile_loop (.inr (.inr rfl)) valid parts]
  rcases head with (_|_)|_|decl <;> cases check <;> cases inc
  all_goals first | rfl | skip
  all_goals
    unfold Initial.conflict
    split <;> rename_i h <;>
      simp only [ScriptSyntax.production,StmtKind.of,forStatement,Initial.parts,forTail,
        List.cons_append,List.nil_append,Option.toList_none,Option.toList_some,List.map_nil,
        List.map_cons,h,ite_true,Bool.false_eq_true,ite_false] <;> rfl

end Ecma262.Runtime.LoopAudit
