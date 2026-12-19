module

public import Ecma262.Runtime.LoopAudit.Compiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.WithAudit
open Grammar ScriptSyntax
open LoopAudit (compile pieces accepted)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- The two nonterminal children retain their grammatical parameters and
spans. Both punctuation and the keyword are original terminal tokens. -/
structure Form (source : Config) (ρ : Env) where
  kw : Token
  lp : Token
  rp : Token
  keyword : kw.text.map Fin.val = [119,105,116,104]
  left : lp.text.map Fin.val = [40]
  right : rp.text.map Fin.val = [41]
  exprTokens : Stream
  exprNodes : List Node
  stmtTokens : Stream
  stmtNodes : List Node

variable {source cfg : Config} {ts : Stream} {params : List Argument} {ρ : Env}
    {r : Realm} {opts : Options} {path : List Nat} {tail : Bool}

def Form.expr (f : Form source ρ) : Node :=
  .production .Expression f.exprTokens
    (bindArgs source ρ [.on .In,.pass .Yield,.pass .Await]) f.exprNodes

def Form.stmt (f : Form source ρ) : Node :=
  .production .Statement f.stmtTokens
    (bindArgs source ρ [.pass .Yield,.pass .Await,.pass .Return]) f.stmtNodes

def Form.children (f : Form source ρ) : List Node :=
  [.terminal [f.kw],.terminal [f.lp],f.expr,.terminal [f.rp],f.stmt]

def Form.tree (f : Form source ρ) (ts : Stream) : Node :=
  .production .WithStatement ts ρ f.children

theorem shape (d : Parse source .WithStatement params ts) :
    ∃ f : Form source (bindArgs source (fun _ => false) params), root d = f.tree ts := by
  cases d with
  | call rule _ sub _ more =>
    cases more
    change ∃ f, Node.production _ _ _ sub.forest = Form.tree f _
    generalize _ ++ [] = stream at sub
    change _ ∈ rulesWithStatement at rule
    simp only [rulesWithStatement,List.mem_singleton] at rule
    cases rule
    cases sub with
    | word kw next =>
      cases next with
      | word lp expr =>
        cases expr with
        | call _ _ _ _ more =>
          cases more with
          | word rp stmt =>
            cases stmt with
            | call _ _ _ _ finish =>
              cases finish
              exact ⟨⟨_,_,_,kw,lp,rp,_,_,_,_⟩,rfl⟩


variable (f : Form source ρ)

def prohibited (cfg : Config) (stmt : Node) : Bool :=
  cfg.strict || cfg.moduleGoal || isLabelledFunction stmt

theorem local_check (opts : Options) (r : Realm) :
    accepted r opts cfg (f.tree ts) =
      if prohibited cfg f.stmt then .error .syntaxError else .ok () := by
  unfold accepted validStatementNode prohibited
  change (if (cfg.moduleGoal || cfg.strict || isLabelledFunction f.stmt)
    then _ else _) = _
  rw [Bool.or_comm cfg.moduleGoal]
  split <;> rfl

theorem rejected (bad : prohibited cfg f.stmt = true) :
    compile r opts (f.tree ts) path cfg tail = .error .syntaxError := by
  have invalid := local_check (ts := ts) (cfg := cfg) f opts r
  rw [bad,ite_eq_left rfl] at invalid
  unfold accepted Form.tree at invalid
  conv => lhs; unfold compile Form.tree; rw [Node.fold]; delta compileNode; rw [invalid]
  rfl

theorem flags :
    Tail.child .WithStatement f.children 2 = false ∧
      Tail.child .WithStatement f.children 4 = true := ⟨rfl,rfl⟩

def parts (e : Syntax.Expr) (s : ScriptBody) : List Piece :=
  [.word [119,105,116,104],.word [40],.expr e,.word [41],.body s]

variable {e : Syntax.Expr} {s : ScriptBody}

private theorem terminal (tok : Token) (flag : Bool) :
    (Node.terminal [tok]).fold (compileNode r opts) path cfg flag =
      .ok (.word (tok.text.map Fin.val)) := by
  suffices (Node.terminal [tok]).fold (compileNode r opts) path cfg flag =
      .ok (.word (spelling [tok])) by simpa [spelling] using this
  rfl

theorem translated
    (expr : compile r opts f.expr (2 :: path) cfg false = .ok (.expr e))
    (body : compile r opts f.stmt (4 :: path) cfg tail = .ok (.body s)) :
    pieces r opts .WithStatement f.children path cfg tail = .ok (parts e s) := by
  unfold pieces Form.children
  simp only [Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil]

  unfold compile at expr body
  have no : (NT.WithStatement == NT.IfStatement) = false := rfl
  obtain ⟨a,b⟩ := flags f
  unfold Form.children at a b
  simp only [terminal, f.keyword, f.left, f.right, no, Bool.false_eq_true, ite_false,
    Nat.reduceAdd,a,b,Bool.and_false,Bool.false_and,Bool.and_true,Bool.true_and,expr,body]
  rfl


def assembled (e : Syntax.Expr) (s : ScriptBody) :=
  s.nested (.with e.code s.code)

theorem compiled
    (expr : compile r opts f.expr (2 :: path) cfg false = .ok (.expr e))
    (body : compile r opts f.stmt (4 :: path) cfg tail = .ok (.body s)) :
    compile r opts (f.tree ts) path cfg tail =
      if prohibited cfg f.stmt then .error .syntaxError
      else .ok (.body (assembled e s)) := by
  cases bad : prohibited cfg f.stmt with
  | true => exact rejected f bad
  | false =>
    have valid := local_check (ts := ts) (cfg := cfg) f opts r
    rw [bad,ite_eq_right (by decide)] at valid
    have lax : cfg.strict = false := by
      simp [prohibited] at bad
      exact bad.1.1
    unfold accepted Form.tree at valid
    conv =>
      lhs; unfold compile Form.tree; rw [Node.fold]; delta compileNode
      rw [valid]; whnf; arg 2
      change pieces r opts _ f.children path cfg tail
      rw [translated f expr body]
    change ScriptSyntax.production r cfg opts .WithStatement (parts e s) = _
    simp only [ScriptSyntax.production,parts,StmtKind.of,lax,Bool.false_eq_true,ite_false]
    rfl


theorem strict_rejected (d : Parse source .WithStatement params ts)
    (strict : cfg.strict = true ∨ cfg.moduleGoal = true) :
    compile r opts (root d) path cfg tail = .error .syntaxError := by
  obtain ⟨g,tree⟩ := shape d
  rw [tree]
  exact rejected g (by rcases strict with h|h <;> simp [prohibited,h])

theorem labelled_rejected (d : Parse source .WithStatement params ts)
    (bad : (StatementErrors.direct (root d) .Statement).any isLabelledFunction = true) :
    compile r opts (root d) path cfg tail = .error .syntaxError := by
  obtain ⟨g,tree⟩ := shape d
  rw [tree] at bad ⊢
  change isLabelledFunction g.stmt = true at bad
  exact rejected g (by simp [prohibited,bad])

end Ecma262.Runtime.WithAudit
