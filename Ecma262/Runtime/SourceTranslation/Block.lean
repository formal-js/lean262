module

public import Ecma262.Runtime.BlockExecution.Quiet
public import Ecma262.Runtime.SourceTranslation.Neutral

@[expose] public section

namespace Ecma262.Runtime.SourceTranslation
open Grammar ScriptSyntax BlockExecution
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def simple (code : IR.Stmt) : ScriptBody := {code}

mutual
/-- The optional StatementList between a block's two delimiters. -/
inductive BlockList : List Node → Prop where
  | nil : BlockList []
  | snoc (prior : BlockList xs) (last : BlockItem x) :
      BlockList [.production .StatementList ts ρ (xs ++ [x])]

inductive BlockItem : Node → Prop where
  | empty : BlockItem (.production .StatementListItem ts ρ [.production .Statement us σ
      [.production .EmptyStatement vs τ [.terminal semi]]])
  | block (body : BlockList xs) :
      BlockItem (.production .StatementListItem ts ρ [.production .Statement us σ
        [.production .BlockStatement vs τ [.production .Block ws φ
          (.terminal l :: xs ++ [.terminal r])]]])
end

namespace BlockList
open Declarations
variable {r : Realm} {opts : Options} {x : Node} {xs : List Node}
    {ts us vs ws l e : Stream} {ρ σ τ φ : Env}

structure Good (r : Realm) (opts : Options) (n : Node) : Prop where
  scopes : Declarations.scopes n = .ok (.same {})
  compiled : ∃ code : IR.Stmt, Quiet r (code.denote r) ∧ Gives r opts n (.body (simple code))

inductive Ready (r : Realm) (opts : Options) : List Node → Prop
  | nil : Ready r opts []
  | body {ts : Stream} {ρ : Env} {xs : List Node} (runs : List IR.Stmt)
      (quiet : ∀ x ∈ runs, Quiet r (x.denote r))
      (scope : scopes (.production .StatementList ts ρ xs) = .ok (.same {}))
      (ok : Gives r opts (.production .StatementList ts ρ xs) (.items (runs.map simple))) :
      Ready r opts [.production .StatementList ts ρ xs]

theorem Good.empty (r : Realm) (opts : Options) :
    Good r opts (.production .StatementListItem ts ρ [.production .Statement us σ
      [.production .EmptyStatement vs τ [.terminal e]]]) := by
  exact ⟨rfl,_,.empty,rfl⟩

theorem Ready.snoc (prev : Ready r opts xs) {ys : List Node}
    (last : Good r opts (.production .StatementListItem us σ ys)) :
    Ready r opts [.production .StatementList ts ρ (xs ++ [.production .StatementListItem us σ ys])] := by
  obtain ⟨scope,run,quiet,ok⟩ := last
  unfold scopes at scope
  unfold Gives at ok
  cases prev with
  | nil =>
    apply Ready.body [run]
    · exact List.forall_mem_singleton.mpr quiet
    · unfold scopes
      rw [List.nil_append,Node.fold,Node.foldChildren,Node.foldChildren,scope]
      rfl
    · unfold Gives
      rw [List.nil_append,Node.fold,Node.foldChildren,Node.foldChildren,ok]
      rfl
  | body runs prior earlier compiled =>
    apply Ready.body (runs ++ [run])
    · rw [List.forall_mem_append,List.forall_mem_singleton]; exact ⟨prior,quiet⟩
    · unfold scopes at *
      rw [List.singleton_append,Node.fold,Node.foldChildren,Node.foldChildren,Node.foldChildren,
        earlier,scope]
      rfl
    · unfold Gives at *
      rw [List.singleton_append,Node.fold,Node.foldChildren,Node.foldChildren,Node.foldChildren,
        compiled,ok,List.map_append]
      rfl

theorem Ready.scope (prev : Ready r opts xs) :
    scopes (.production .Block ws φ (.terminal l :: xs ++ [.terminal e])) = .ok (.same {}) := by
  cases prev with
  | nil => rfl
  | body _ _ eq _ =>
    unfold scopes at *
    rw [List.cons_append,List.singleton_append,Node.fold,Node.foldChildren,Node.foldChildren,
      Node.foldChildren,Node.foldChildren,eq]
    rfl

theorem valid {n : Node} (ok : scopes n = .ok (.same {})) (legacy : Bool) :
    Grammar.LegacyFunctions.validBlock n legacy = .ok true := by
  unfold Grammar.LegacyFunctions.validBlock lexicallyDeclaredNames varDeclaredNames
  rw [ok]
  rfl

theorem fields (runs : List IR.Stmt) :
    blockDecls (ScriptBody.list (runs.map simple)) = [] ∧
    blockVars (ScriptBody.list (runs.map simple)) = [] ∧
    (ScriptBody.list (runs.map simple)).freeBreak = false ∧
    (ScriptBody.list (runs.map simple)).freeContinue = false := by
  induction runs with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons _ _ ih => exact ih

/-- A block without declarations. -/
def execute (runs : List IR.Stmt) : IR.Stmt := .block [] runs false

theorem execute_denote (r : Realm) (runs : List IR.Stmt) :
    (execute runs).denote r = blockStatement r [] (runs.map (·.denote r)) false (some (await r)) := by
  simp only [execute,IR.Stmt.denote,IR.Stmt.denoteAll_eq,List.map_nil]

theorem produced (runs : List IR.Stmt) (legacy : Bool) :
    block legacy (runs.map simple) = .ok (.block (simple (execute runs)) []) := by
  obtain ⟨decls,vars,br,ct⟩ := fields runs
  have codes : (runs.map simple).map ScriptBody.code = runs := by
    simp [List.map_map,Function.comp_def,simple]
  unfold block checkBlock blockNames ScriptBody.nested
  simp only [decls,vars,br,ct,codes]
  cases legacy <;> rfl

theorem compiled_block (prev : Ready r opts xs) :
    ∃ runs, Quiet r ((execute runs).denote r) ∧
      Gives r opts (.production .Block ws φ (.terminal l :: xs ++ [.terminal e]))
        (.block (simple (execute runs)) []) := by
  let n := Node.production .Block ws φ (.terminal l :: xs ++ [.terminal e])
  have checked := valid (prev.scope (ws := ws) (φ := φ) (l := l) (e := e))
  have statement (cfg : Config) (web catchVar : Bool) :
      validStatementNode cfg web catchVar n = .ok () := by
    unfold validStatementNode n
    simp only [Node.symbol,checked]; rfl
  have check (legacy : Bool) (p : Syntax.Translation Piece) :
      checkBlockNode n legacy p = p := by
    unfold checkBlockNode n
    rw [checked]
  unfold n at check statement
  cases prev with
  | nil =>
    refine ⟨[],by rw [execute_denote]; exact .block [] (by simp),?_⟩
    unfold Gives
    rw [List.cons_append,List.nil_append,Node.fold,Node.foldChildren,Node.foldChildren,Node.foldChildren]
    funext path cfg tail
    simp only [List.cons_append,List.nil_append] at statement check
    simp only [compileNode,exprGuard_production,stmtGuard_production,statement,productionPiece,
      genericPiece,assemble,NodeKind.of,check]
    exact produced [] ((r.browser || cfg.annexB) && !cfg.strict)
  | body runs quiet _ compiled =>
    have all : ∀ item ∈ runs.map (·.denote r), Quiet r item := by
      simpa using quiet
    refine ⟨runs,by rw [execute_denote]; exact .block _ all,?_⟩
    unfold Gives at *
    rw [List.cons_append,List.singleton_append,Node.fold,Node.foldChildren,Node.foldChildren,Node.foldChildren,Node.foldChildren,compiled]
    funext path cfg tail
    simp only [List.cons_append,List.nil_append] at statement check
    simp only [compileNode,exprGuard_production,stmtGuard_production,statement,productionPiece,
      genericPiece,assemble,NodeKind.of,check]
    exact produced runs ((r.browser || cfg.annexB) && !cfg.strict)

theorem Ready.block (body : Ready r opts xs) :
    Good r opts (.production .StatementListItem ts ρ [.production .Statement us σ
        [.production .BlockStatement vs τ [.production .Block ws φ
          (.terminal l :: xs ++ [.terminal e])]]]) := by
  refine ⟨?_,?_⟩
  · have h := body.scope (ws := ws) (φ := φ) (l := l) (e := e)
    unfold scopes at *
    rw [Node.fold,Node.foldChildren,Node.foldChildren,Node.fold,Node.foldChildren,
      Node.foldChildren,Node.fold,Node.foldChildren,Node.foldChildren,h]
    rfl
  · obtain ⟨runs,quiet,ok⟩ := compiled_block (ws := ws) (φ := φ) (l := l) (e := e) body
    refine ⟨execute runs,quiet,?_⟩
    unfold Gives at *
    rw [Node.fold,Node.foldChildren,Node.foldChildren,Node.fold,Node.foldChildren,
      Node.foldChildren,Node.fold,Node.foldChildren,Node.foldChildren,ok]
    rfl

theorem ready (body : BlockList xs) (r : Realm) (opts : Options) : Ready r opts xs := by
  induction body using BlockList.rec (motive_2 := fun x _ => Good r opts x) with
  | nil => exact .nil
  | snoc _ last prev ok => cases last <;> exact prev.snoc ok
  | empty => exact Good.empty r opts
  | block _ body => exact body.block

end BlockList

theorem BlockItem.neutral (item : BlockItem n) : Neutral n := by
  induction item using BlockItem.rec
    (motive_1 := fun xs _ => ∀ x ∈ xs, Neutral x) with
  | nil _ m => cases m
  | snoc _ _ prev last _ m =>
    cases List.mem_singleton.mp m
    apply Neutral.parent (by decide)
    rw [List.forall_mem_append,List.forall_mem_singleton]; exact ⟨prev,last⟩
  | empty =>
    apply Neutral.parent (by decide)
    rw [List.forall_mem_singleton]
    apply Neutral.parent (by decide)
    rw [List.forall_mem_singleton]
    exact .parent (by decide) (by simp [Neutral.terminal])
  | block _ inner =>
    apply Neutral.parent (by decide)
    rw [List.forall_mem_singleton]
    apply Neutral.parent (by decide)
    rw [List.forall_mem_singleton]
    apply Neutral.parent (by decide)
    rw [List.forall_mem_singleton]
    apply Neutral.parent (by decide)
    rw [List.forall_mem_append,List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨⟨.terminal _,inner⟩,.terminal _⟩

end Ecma262.Runtime.SourceTranslation
