module

public import Ecma262.Runtime.WhileAudit.Compiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.WhileAudit
open Grammar ScriptSyntax LoopAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

section
variable {p : Phase} {tree test stmt : Node} {r : Realm} {cfg : Config}
    {opts : Options} {path : List Nat} {tail : Bool} {e : Syntax.Expr} {s : ScriptBody}
    {ts : Grammar.Stream} {ρ : Env} {labels : List JSString}

private def worker (cfg : Config) (path : List Nat) (tail : Bool) (nt : NT) (xs : List Node)
    : CompilePiece × Nat → Syntax.Translation Piece
  | (g,i) => Bind.bind (g (i::path) cfg (Tail.child nt xs i && tail)) pure

/-- Each labelled item marks an empty block scope on the way out.
Keep this metadata as well as the program used by LabelledEvaluation. -/
def enclose (s : ScriptBody) : List JSString → ScriptBody
  | [] => s
  | name :: rest => ({enclose s rest with blockScope := some []} : ScriptBody).withLabel name

theorem enclose_run (s : ScriptBody) (labels : List JSString) :
    (enclose s labels).code = (wrapLabels labels s).code ∧
      (enclose s labels).labelledRun = (wrapLabels labels s).labelledRun := by
  induction labels with
  | nil => exact ⟨rfl,rfl⟩
  | cons name rest ih =>
    simp only [enclose,wrapLabels,List.foldr_cons,ScriptBody.withLabel,ScriptBody.withLabels]
    unfold wrapLabels at ih
    rw [ih.1,ih.2]
    exact ⟨rfl,rfl⟩

private theorem singleton (kind : nt = .IterationStatement ∨ nt = .BreakableStatement ∨ nt = .Statement)
    (inside : compile r opts tree (0::path) cfg tail = .ok (.body s)) :
    compile r opts (.production nt ts ρ [tree]) path cfg tail = .ok (.body s) := by
  have flag : Tail.child nt [tree] 0 = true := by rcases kind with rfl|rfl|rfl <;> rfl
  rcases kind with rfl|rfl|rfl
  all_goals
    unfold compile at *
    rw [Node.fold,Node.foldChildren,Node.foldChildren]
    conv =>
      lhs; whnf; pattern List.mapM _ _
      change (List.mapM (worker cfg path tail _ [tree]) _ : Syntax.Translation (List Piece))
      simp only [List.zipIdx_cons,List.mapM_cons,worker,flag,Bool.and_true,Bool.true_and,Node.children,inside]
    rfl

private theorem item (inside : compile r opts (.production .Statement st ρ' ss) (0::path) cfg tail =
      .ok (.body s)) :
    compile r opts (.production .LabelledItem ts ρ [.production .Statement st ρ' ss]) path cfg tail =
      .ok (.body {s with blockScope := some []}) := by
  have valid : accepted r opts cfg (.production .LabelledItem ts ρ [.production .Statement st ρ' ss]) =
      .ok () := by
    simp [accepted,validStatementNode,Node.symbol,StatementErrors.direct,Node.children]
    rfl
  unfold accepted at valid
  unfold compile at *
  conv =>
    lhs; rw [Node.fold,Node.foldChildren,Node.foldChildren]; delta compileNode; rw [valid]; whnf
  change (do
    let .body item ← (Node.production .Statement st ρ' ss).fold (compileNode r opts) (0::path) cfg tail
      | throw (.unsupported (some .LabelledItem))
    return .body {item with blockScope := some []} : Syntax.Translation Piece) = _
  rw [inside]
  rfl

private theorem label (colon : spelling w = [58])
    (bind : compile r opts idNode (0::path) cfg false = .ok (.name name))
    (inside : compile r opts itemNode (2::path) cfg tail = .ok (.body s)) :
    compile r opts (.production .LabelledStatement ts ρ [idNode,.terminal w,itemNode]) path cfg tail =
      .ok (.body (s.withLabel name)) := by
  have first : Tail.child .LabelledStatement [idNode,.terminal w,itemNode] 0 = false := rfl
  have last : Tail.child .LabelledStatement [idNode,.terminal w,itemNode] 2 = true := rfl
  have delimiter : (Node.terminal w).fold (compileNode r opts) =
      fun _ _ _ => .ok (.word [58]) := by rw [← colon];rfl
  unfold compile at *
  rw [Node.fold,Node.foldChildren,Node.foldChildren,Node.foldChildren,Node.foldChildren]
  conv =>
    lhs; whnf; pattern List.mapM _ _
    change (List.mapM (worker cfg path tail .LabelledStatement [idNode,.terminal w,itemNode]) _ :
      Syntax.Translation (List Piece))
    simp only [List.zipIdx_cons,List.mapM_cons,worker,first,last,Bool.and_false,Bool.false_and,Bool.and_true,Bool.true_and,
      Nat.reduceAdd,bind,delimiter,inside]
  rfl

end

/-- The loop may occur inside a chain of labelled statements. Compiler
paths include the LabelledItem wrapper and the colon. Each name is the
actual translated LabelIdentifier, including any identifier escapes. -/
inductive Embedded (r : Realm) (opts : Options) (cfg : Config) (tail : Bool) (p : Phase)
    (e : Syntax.Expr) (s : ScriptBody) : List Nat → Node → List JSString → Prop where
  | base (layout : Layout p tree test stmt) (legal : isLabelledFunction stmt = false)
      (operands : Children r opts cfg path tail p test stmt e s) :
    Embedded r opts cfg tail p e s path tree []
  | chain (tag : nt = .IterationStatement ∨ nt = .BreakableStatement ∨ nt = .Statement)
      (sub : Embedded r opts cfg tail p e s (0::path) tree labels) :
    Embedded r opts cfg tail p e s path (.production nt ts ρ [tree]) labels
  | labelled (colon : spelling w = [58])
      (bind : compile r opts (.production .LabelIdentifier lt lρ ls) (0::path) cfg false =
        .ok (.name name))
      (sub : Embedded r opts cfg tail p e s (0::2::path) (.production .Statement st sρ ss) labels) :
    Embedded r opts cfg tail p e s path (.production .LabelledStatement ts ρ
      [.production .LabelIdentifier lt lρ ls,.terminal w,
       .production .LabelledItem it iρ [.production .Statement st sρ ss]]) (name::labels)

variable {p : Phase} {tree test stmt : Node} {r : Realm} {cfg : Config}
    {opts : Options} {path : List Nat} {tail : Bool} {e : Syntax.Expr} {s : ScriptBody}
    {ts : Grammar.Stream} {ρ : Env} {labels : List JSString}

theorem Embedded.compile (syntaxTree : Embedded r opts cfg tail p e s path tree labels) :
    LoopAudit.compile r opts tree path cfg tail =
      .ok (.body (enclose (loopBody (loopCode e.code s.code p) s.variables) labels)) := by
  induction syntaxTree with
  | base layout legal operands => exact layout.compile legal operands
  | chain tag _ ih => exact singleton tag ih
  | labelled colon bind _ ih => exact label colon bind (item ih)

theorem Embedded.execution (syntaxTree : Embedded r opts cfg tail p e s path tree labels)
    (δ : Dispatch) (h final : Heap) (out : Outcome Completion) :
    (∃ script, LoopAudit.compile r opts tree path cfg tail = .ok (.body script) ∧
      Runs δ h (script.run r) final out) ↔
      ∃ raw, Finishes δ r (e.eval r) (s.run r) labels p .undefined h final raw ∧
        out = raw.map (normalize labels) := by
  have same (b : ScriptBody) : (enclose b labels).run r = (wrapLabels labels b).run r := by
    simp only [ScriptBody.run,(enclose_run b labels).1]
  rw [syntaxTree.compile]
  refine Iff.trans ?_ (labelled_iff e.code s)
  constructor
  · rintro ⟨_,eq,ran⟩
    cases eq
    rwa [same] at ran
  · intro ran
    exact ⟨_,rfl,by rwa [same]⟩

end Ecma262.Runtime.WhileAudit
