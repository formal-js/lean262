module

public import Ecma262.Runtime.SwitchAudit.Compiler

@[expose] public section

namespace Ecma262.Runtime.SwitchAudit
open Grammar ScriptSyntax
open LoopAudit (compile pieces accepted)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- The induction hypotheses from the expression and statement-list
compilers, indexed by the same leaf-first path used by compileNode.
Only leaves actually present in the switch are inspected. -/
structure Inputs where
  realm : Realm
  options : Options
  cfg : Config
  tail : Bool
  expr : List Nat → Syntax.Expr
  items : List Nat → List ScriptBody

abbrev Path := List Nat

def Inputs.trans (i : Inputs) (n : Node) (path : Path) (tail : Bool) :=
  compile i.realm i.options n path i.cfg tail

inductive Checked (i : Inputs) : Node → Path → Prop where
  | expr (sym : n.symbol = some .Expression)
      (result : i.trans n path false = .ok (.expr (i.expr path))) : Checked i n path
  | items (sym : n.symbol = some .StatementList)
      (result : i.trans n path i.tail = .ok (.items (i.items path))) : Checked i n path
  | node (other : n.symbol ≠ some .Expression ∧ n.symbol ≠ some .StatementList)
      (ok : accepted i.realm i.options i.cfg n = .ok ())
      (valid : n.symbol = some .CaseBlock →
        Grammar.LegacyFunctions.validBlock n (legacy i.realm i.cfg) = .ok true)
      (children : ∀ j child, n.children[j]? = some child → Checked i child (j::path)) :
      Checked i n path

variable {i : Inputs} {n : Node} {path : Path} {source : Config} {ts : Stream} {ρ : Env}

theorem Checked.expression (ready : Checked i n path) (sym : n.symbol = some .Expression) :
    i.trans n path false = .ok (.expr (i.expr path)) := by
  cases ready with
  | expr _ result => exact result
  | items bad => rw [sym] at bad; contradiction
  | node no => exact False.elim (no.1 sym)

theorem Checked.statements (ready : Checked i n path) (sym : n.symbol = some .StatementList) :
    i.trans n path i.tail = .ok (.items (i.items path)) := by
  cases ready with
  | items _ result => exact result
  | expr bad => rw [sym] at bad; contradiction
  | node no => exact False.elim (no.2 sym)

def Inputs.body (i : Inputs) (n : Node) (path : Path) (position : Nat) : ScriptBody :=
  if position < n.children.length then ScriptBody.list (i.items (position::path))
  else {code := .empty}

def Inputs.entry (i : Inputs) (n : Node) (path : Path) : IR.Exp × ScriptBody :=
  ((i.expr (1::path)).code,i.body n path 3)

def Inputs.rows (i : Inputs) (n : Node) : Path → Cases :=
  n.fold fun node below path =>
    match node.children,below with
    | [c],_ => [i.entry c (0::path)]
    | [_,c],[prev,_] => prev (0::path) ++ [i.entry c (1::path)]
    | _,_ => []

theorem compile_clause (tree : Clause source n) (ready : Checked i n path) :
    i.trans n path i.tail = .ok (.cases [i.entry n path]) := by
  cases tree with
  | @make test stmts kw sep span env expr body _ _ =>
    cases ready with
    | expr bad | items bad => simp [Node.symbol] at bad
    | node _ ok _ children =>
      have left := (children 1 test rfl).expression expr.symbol
      unfold Inputs.trans compile at left
      cases stmts with
      | none =>
        have ps : pieces i.realm i.options .CaseClause
            [.terminal kw,test,.terminal sep] path i.cfg i.tail =
            .ok [.word (spelling kw),.expr (i.expr (1::path)),.word (spelling sep)] := by
          simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil]
          simp [Tail.child,expr.symbol,show (NT.Expression == NT.StatementList) = false from rfl,left]
          rfl
        exact compile_node (by decide) ok ps
      | some s =>
        have right := (children 3 s rfl).statements (body s rfl).symbol
        unfold Inputs.trans compile at right
        have ps : pieces i.realm i.options .CaseClause
            [.terminal kw,test,.terminal sep,s] path i.cfg i.tail =
            .ok [.word (spelling kw),.expr (i.expr (1::path)),.word (spelling sep),
              .items (i.items (3::path))] := by
          simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil]
          simp [Tail.child,expr.symbol,show (NT.Expression == NT.StatementList) = false from rfl,(body s rfl).symbol,left,right]
          rfl
        exact compile_node (by decide) ok ps

theorem compile_default (tree : Default source n) (ready : Checked i n path) :
    i.trans n path i.tail = .ok (.defaultClause (i.body n path 2)) := by
  cases tree with
  | @make stmts kw sep span env body _ _ =>
    cases ready with
    | expr bad | items bad => simp [Node.symbol] at bad
    | node _ ok _ children =>
      cases stmts with
      | none =>
        have ps : pieces i.realm i.options .DefaultClause
            [.terminal kw,.terminal sep] path i.cfg i.tail =
            .ok [.word (spelling kw),.word (spelling sep)] := rfl
        exact compile_node (by decide) ok ps
      | some s =>
        have right := (children 2 s rfl).statements (body s rfl).symbol
        unfold Inputs.trans compile at right
        have ps : pieces i.realm i.options .DefaultClause
            [.terminal kw,.terminal sep,s] path i.cfg i.tail =
            .ok [.word (spelling kw),.word (spelling sep),.items (i.items (2::path))] := by
          simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil]
          simp [Tail.child,(body s rfl).symbol,right]
          rfl
        exact compile_node (by decide) ok ps

theorem compile_chain (tree : Chain source n) (ready : Checked i n path) :
    i.trans n path i.tail = .ok (.cases (i.rows n path)) := by
  induction tree generalizing path with
  | @first c span env one =>
    cases ready with
    | expr bad | items bad => simp [Node.symbol] at bad
    | node _ ok _ children =>
      have inner := compile_clause one (children 0 c rfl)
      unfold Inputs.trans compile at inner
      have ps : pieces i.realm i.options .CaseClauses [c] path i.cfg i.tail =
          .ok [.cases [i.entry c (0::path)]] := by
        simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil]
        simp [Tail.child,inner]
        rfl
      exact compile_node (by decide) ok ps
  | @snoc prev c span env earlier last ih =>
    cases ready with
    | expr bad | items bad => simp [Node.symbol] at bad
    | node _ ok _ children =>
      have left := ih (children 0 prev rfl)
      have right := compile_clause last (children 1 c rfl)
      unfold Inputs.trans compile at left right
      have ps : pieces i.realm i.options .CaseClauses [prev,c] path i.cfg i.tail =
          .ok [.cases (i.rows prev (0::path)),.cases [i.entry c (1::path)]] := by
        simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil]
        simp [Tail.child,left,right]
        rfl
      exact compile_node (by decide) ok ps

end Ecma262.Runtime.SwitchAudit
