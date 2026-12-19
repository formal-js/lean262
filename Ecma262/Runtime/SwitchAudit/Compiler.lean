module

public import Ecma262.Runtime.SwitchAudit.Grammar
public import Ecma262.Runtime.LoopAudit.Compiler

@[expose] public section

namespace Ecma262.Runtime.SwitchAudit
open Grammar ScriptSyntax
open LoopAudit (compile pieces accepted)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- Both groups of clauses in source order. A second group only exists
when a default clause is present. -/
structure Plan where
  before : Cases
  fallback : Option (ScriptBody × Cases)

def clauses (xs : Cases) := xs.map (fun (expr,s) => IR.Clause.mk expr s.code)

def Plan.cases (p : Plan) : IR.Cases :=
  match p.fallback with
  | none => .clauses (clauses p.before)
  | some (s,after) => .withDefault (clauses p.before) s.code (clauses after)

/-- The CaseBlock that switch evaluation receives. -/
def Plan.block (p : Plan) (r : Realm) : CaseBlock := p.cases.denote r

theorem Plan.block_eq (p : Plan) (r : Realm) :
    p.block r = ⟨p.before.map (fun (e,s) => CaseClause.mk (e.denote r) (s.run r)),
      p.fallback.map (fun (s,after) =>
        (s.run r,after.map (fun (e,s) => CaseClause.mk (e.denote r) (s.run r))))⟩ := by
  rcases p with ⟨before,_ | ⟨s,after⟩⟩ <;>
    simp [Plan.block,Plan.cases,clauses,IR.Cases.denote,IR.Clause.denoteAll_eq,IR.Clause.denote,
      ScriptBody.run]

def Plan.bodies (p : Plan) : List ScriptBody :=
  let d := p.fallback.map Prod.fst
  let after := (p.fallback.map Prod.snd).getD []
  p.before.map Prod.snd ++ d.toList ++ after.map Prod.snd

def Plan.all (p : Plan) := ScriptBody.list p.bodies

def Plan.valid (p : Plan) (legacy : Bool) : Bool :=
  !p.all.usingDecl && (legacy ||
    (decide (blockNames p.all).Nodup && !(blockNames p.all).any
      ((blockVars p.all).flatMap IR.VarDecl.names).contains))

theorem valid_iff (p : Plan) (legacy : Bool) :
    p.valid legacy ↔
      (∀ s ∈ p.bodies, s.usingDecl = false) ∧
      (legacy ∨ ((blockNames p.all).Nodup ∧
        ∀ n ∈ blockNames p.all, n ∉ (blockVars p.all).flatMap IR.VarDecl.names)) := by
  have usingEq : p.all.usingDecl = p.bodies.any ScriptBody.usingDecl := rfl
  simp [Plan.valid,usingEq]

def legacy (r : Realm) (cfg : Config) := (r.browser || cfg.annexB) && !cfg.strict

def Plan.piece (p : Plan) : Piece := .caseBlock p.all p.cases

def Plan.check (p : Plan) (leg : Bool) (part : Piece) : Syntax.Translation Piece :=
  if p.valid leg then .ok part else .error .syntaxError

/-- The declarations that switch evaluation instantiates. -/
def Plan.decls (p : Plan) : List BlockDeclaration := (blockDecls p.all).map IR.BlockDecl.denote

def Plan.statement (p : Plan) (e : IR.Exp) (leg : Bool) : ScriptBody :=
  {code := .switch e (blockDecls p.all) p.cases leg,
   variables := blockVars p.all,freeContinue := p.all.freeContinue}

theorem Plan.statement_run (p : Plan) (r : Realm) (e : IR.Exp) (leg : Bool) :
    (p.statement e leg).run r =
      breakable (fun _ => switchStatement r (e.denote r) p.decls (p.block r) leg) [] := rfl

theorem plan_declarations (p : Plan) : blockDecls p.all = p.bodies.flatMap blockDecls := rfl

theorem plan_continue (p : Plan) (e : IR.Exp) (leg : Bool) :
    (p.statement e leg).freeContinue ↔ ∃ s ∈ p.bodies, s.freeContinue :=
  List.any_eq_true

theorem block_assembly (leg : Bool) (before : Cases) (d : Option ScriptBody)
    (after : Cases) (shape : d = none → after = []) :
    switchBlock leg before d after =
      let p := Plan.mk before (d.map (·,after))
      p.check leg p.piece := by
  have check (p : Plan) :
      (do
        if p.all.usingDecl then throw Syntax.Gap.syntaxError
        checkBlock p.all leg .CaseBlock (pure p.piece)) = p.check leg p.piece := by
    unfold Plan.check Plan.valid checkBlock
    dsimp only
    cases p.all.usingDecl <;> cases leg <;> cases decide (blockNames p.all).Nodup <;>
      cases (blockNames p.all).any ((blockVars p.all).flatMap IR.VarDecl.names).contains <;> rfl
  cases d with
  | none =>
    specialize shape rfl
    subst after
    exact check ⟨before,none⟩
  | some d =>
    exact check ⟨before,some (d,after)⟩

variable {r : Realm} {opts : Options} {cfg : Config} {path : List Nat} {tail : Bool}
  {ts : Stream} {ρ : Env} {ns : List Node} {nt : NT} {ps : List Piece}

def levels : List NT := [.CaseClause,.DefaultClause,.CaseClauses,.SwitchStatement]

theorem compile_node (level : nt ∈ levels)
    (ok : accepted r opts cfg (.production nt ts ρ ns) = .ok ())
    (children : pieces r opts nt ns path cfg tail = .ok ps) :
    compile r opts (.production nt ts ρ ns) path cfg tail =
      ScriptSyntax.production r cfg opts nt ps := by
  unfold accepted at ok
  simp only [levels,List.mem_cons,List.not_mem_nil,or_false] at level
  rcases level with rfl|rfl|rfl|rfl
  all_goals
    conv =>
      lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [ok]; whnf; arg 2
      change pieces r opts _ ns path cfg tail
      rw [children]
    rfl

theorem compile_block
    (ok : accepted r opts cfg (.production .CaseBlock ts ρ ns) = .ok ())
    (valid : Grammar.LegacyFunctions.validBlock (.production .CaseBlock ts ρ ns) (legacy r cfg) =
      .ok true)
    (children : pieces r opts .CaseBlock ns path cfg tail = .ok ps) :
    compile r opts (.production .CaseBlock ts ρ ns) path cfg tail =
      ScriptSyntax.production r cfg opts .CaseBlock ps := by
  unfold accepted at ok
  unfold legacy at valid
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [ok]; whnf; arg 2
    change pieces r opts _ ns path cfg tail
    rw [children]
  change (do
    return ← checkBlockNode (.production .CaseBlock ts ρ ns) ((r.browser || cfg.annexB) && !cfg.strict)
      (ScriptSyntax.production r cfg opts .CaseBlock ps)) = _
  unfold checkBlockNode
  rw [valid]

theorem reject_node (level : nt = .CaseBlock ∨ nt = .CaseClause ∨ nt = .DefaultClause)
    (bad : accepted r opts cfg (.production nt ts ρ ns) = .error .syntaxError) :
    compile r opts (.production nt ts ρ ns) path cfg tail = .error .syntaxError := by
  unfold accepted at bad
  rcases level with rfl|rfl|rfl
  all_goals
    conv => lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [bad]
    rfl

theorem reject_using (kind : nt = .CaseClause ∨ nt = .DefaultClause)
    (usingDecl : (StatementErrors.direct (.production nt ts ρ ns) .StatementList).any
        StatementErrors.containsUsing = true) :
    compile r opts (.production nt ts ρ ns) path cfg tail = .error .syntaxError := by
  apply reject_node (.inr kind)
  rcases kind with rfl|rfl <;>
    simp only [accepted,validStatementNode,Node.symbol,usingDecl,ite_true] <;> rfl

theorem reject_block
    (bad : Grammar.LegacyFunctions.validBlock (.production .CaseBlock ts ρ ns)
      ((cfg.annexB || r.browser) && !(cfg.strict || cfg.moduleGoal)) = .ok false) :
    compile r opts (.production .CaseBlock ts ρ ns) path cfg tail = .error .syntaxError := by
  apply reject_node (.inl rfl)
  rw [Bool.and_comm,Bool.or_comm cfg.strict] at bad
  simp only [accepted,validStatementNode,Node.symbol,bad]
  rfl

end Ecma262.Runtime.SwitchAudit
