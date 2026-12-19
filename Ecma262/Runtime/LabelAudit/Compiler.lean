module

public import Ecma262.Runtime.LabelAudit.Grammar
public import Ecma262.Runtime.LabelAudit.Identifier

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LabelAudit
open Grammar ScriptSyntax LoopAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {k : Kind} {tree idNode body : Node} {r : Realm} {opts : Options} {cfg : Config}
    {tail : Bool} {path : List Nat} {answer : Syntax.Translation ScriptBody}

/-- A direct declaration remains a declaration of the enclosing block.
LabelledItem : Statement contributes no lexically scoped declarations,
even if that statement begins with another label. -/
def prepare (k : Kind) (s : ScriptBody) : ScriptBody :=
  match k with
  | .statement => {s with blockScope := some []}
  | .declaration => s

def effective (r : Realm) (cfg : Config) := {cfg with annexB := cfg.annexB || r.browser}

def decode (cfg : Config) (node : Node) : Syntax.Translation JSString :=
  if validIdentifier (cfg.strict || cfg.moduleGoal) cfg.moduleGoal node then
    match identifierStringValue node with
    | some name => .ok name
    | none => .error .stringLimit
  else .error .syntaxError

def checkItem (cfg : Config) (k : Kind) (answer : Syntax.Translation ScriptBody) :
    Syntax.Translation ScriptBody :=
  if k.allowed cfg then answer.map (prepare k) else .error .syntaxError

def assemble (r : Realm) (cfg : Config) (k : Kind) (node : Node)
    (answer : Syntax.Translation ScriptBody) : Syntax.Translation ScriptBody :=
  match decode cfg node with
  | .error e => .error e
  | .ok name => (checkItem (effective r cfg) k answer).map (·.withLabel name)

/-- The only recursive translation hypothesis. In particular neither
LabelIdentifier nor LabelledItem is supplied by the caller. -/
def Child (r : Realm) (opts : Options) (cfg : Config) (path : List Nat) (tail : Bool)
    (body : Node) (answer : Syntax.Translation ScriptBody) : Prop :=
  compile r opts body (0::2::path) cfg tail = answer.map Piece.body

private theorem identifier_map (tag : idNode.symbol = some .LabelIdentifier) :
    compile r opts idNode path cfg tail = (decode cfg idNode).map Piece.name := by
  rw [identifier _ tag]
  unfold decode
  split
  · cases identifierStringValue idNode <;> rfl
  · rfl

private def worker (cfg : Config) (path : List Nat) (tail : Bool) (nt : NT) (xs : List Node)
    : CompilePiece × Nat → Syntax.Translation Piece
  | (g,i) => Bind.bind (g (i::path) cfg (Tail.child nt xs i && tail)) pure

private theorem item_check :
    accepted r opts cfg (.production .LabelledItem ts ρ [.production k.goal st σ xs]) =
      if k.allowed (effective r cfg) then .ok () else .error .syntaxError := by
  cases k
  · simp [accepted,validStatementNode,Node.symbol,StatementErrors.direct,Node.children,Kind.goal,
      Kind.allowed]
    rfl
  · cases h : (cfg.annexB || r.browser) <;> cases t : (cfg.strict || cfg.moduleGoal) <;>
      simp [accepted,validStatementNode,Node.symbol,StatementErrors.direct,Node.children,
        Kind.goal,Kind.allowed,effective,h,t,Bool.or_comm cfg.moduleGoal] <;> rfl

private theorem item_compile
    (child : Child r opts cfg path tail (.production k.goal st σ xs) answer) :
    compile r opts (.production .LabelledItem ts ρ [.production k.goal st σ xs])
      (2::path) cfg tail = (checkItem (effective r cfg) k answer).map Piece.body := by
  have acceptedItem := item_check (r := r) (opts := opts) (cfg := cfg)
    (ts := ts) (ρ := ρ) (k := k) (st := st) (σ := σ) (xs := xs)
  unfold accepted at acceptedItem
  unfold Child compile at child
  conv =>
    lhs; unfold compile;rw [Node.fold,Node.foldChildren,Node.foldChildren]
    delta compileNode;rw [acceptedItem]
  unfold checkItem
  cases allowed : k.allowed (effective r cfg) with
  | false => rfl
  | true =>
    cases k with
    | statement =>
      change (do
        let .body item ← (Node.production .Statement st σ xs).fold (compileNode r opts)
          (0::2::path) cfg tail | throw (.unsupported (some .LabelledItem))
        return .body {item with blockScope := some []} : Syntax.Translation Piece) = _
      rw [show Kind.statement.goal = .Statement from rfl] at child
      rw [child]
      cases answer <;> rfl
    | declaration =>
      let decl := Node.production .FunctionDeclaration st σ xs
      have last : Tail.child .LabelledItem [decl] 0 = true := rfl
      change decl.fold (compileNode r opts) (0::2::path) cfg tail = _ at child
      conv =>
        lhs;whnf;pattern List.mapM _ _
        change (List.mapM (worker cfg (2::path) tail .LabelledItem [decl])
          [(decl.fold (compileNode r opts),0)] : Syntax.Translation (List Piece))
        rw [List.mapM_cons,worker,last,Bool.true_and,child]
      cases answer <;> rfl

private theorem label_compile (colon : spelling w = [58])
    (tag : idNode.symbol = some .LabelIdentifier)
    (inside : compile r opts itemNode (2::path) cfg tail =
      (checkItem (effective r cfg) k answer).map Piece.body) :
    compile r opts (.production .LabelledStatement ts ρ [idNode,.terminal w,itemNode]) path cfg tail =
      (assemble r cfg k idNode answer).map Piece.body := by
  have first : Tail.child .LabelledStatement [idNode,.terminal w,itemNode] 0 = false := rfl
  have last : Tail.child .LabelledStatement [idNode,.terminal w,itemNode] 2 = true := rfl
  have delimiter : (Node.terminal w).fold (compileNode r opts) =
      fun _ _ _ => .ok (.word [58]) := by rw [← colon];rfl
  have bind := identifier_map (r := r) (opts := opts) (cfg := cfg) (path := 0::path)
    (tail := false) tag
  unfold compile at *
  rw [Node.fold,Node.foldChildren,Node.foldChildren,Node.foldChildren,Node.foldChildren]
  conv =>
    lhs; whnf; pattern List.mapM _ _
    change (List.mapM (worker cfg path tail .LabelledStatement [idNode,.terminal w,itemNode]) _ :
      Syntax.Translation (List Piece))
    simp only [List.zipIdx_cons,List.mapM_cons,worker,first,last,Bool.and_false,Bool.false_and,Bool.and_true,Bool.true_and,
      Nat.reduceAdd,bind,delimiter,inside]
  unfold assemble
  cases decode cfg idNode <;> cases checkItem (effective r cfg) k answer <;> rfl

theorem Layout.compile (layout : Layout k tree idNode body)
    (child : Child r opts cfg path tail body answer) :
    LoopAudit.compile r opts tree path cfg tail = (assemble r cfg k idNode answer).map Piece.body := by
  cases layout with
  | mk colon => exact label_compile colon rfl (item_compile child)

theorem Layout.translate (layout : Layout k tree idNode body)
    (ready : runtimeCoversReady tree = true) (child : Child r opts cfg path false body answer) :
    translateBody r cfg opts tree path = (assemble r cfg k idNode answer).map Piece.body := by
  have flag : Tail.functionRoot cfg.strict tree = false := by
    cases layout <;> cases cfg.strict <;> rfl
  unfold translateBody
  rw [ready,flag]
  exact layout.compile child

end Ecma262.Runtime.LabelAudit
