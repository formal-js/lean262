module

public import Ecma262.Runtime.ComparisonAudit.Effects

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ComparisonAudit
open Grammar ScriptSyntax ReferenceRecords

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def compile (r : Realm) (opts : Options) (node : Node) := node.fold (compileNode r opts)

/-- The evaluation of a Boolean-valued operator. -/
def booleanEval (p : Program Bool) : Evaluation :=
  do return .value (← (do return .boolean (← p) : Program Value))

def pieces (r : Realm) (opts : Options) (nt : NT) (ns : List Node)
    (path : List Nat) (cfg : Config) (tail : Bool) : Syntax.Translation (List Piece) :=
  (Node.foldChildren (compileNode r opts) ns).zipIdx.mapM fun (f,i) => do
    let part ← f (i::path) cfg (Tail.child nt ns i && tail)
    if nt == .IfStatement then ifArm cfg ns[i]? part else pure part

variable {r : Realm} {opts : Options} {cfg : Config} {path : List Nat}
    {lhs rhs : Node} {op ts : Stream} {ρ : Env} {x y : Syntax.Expr} {cmp : ComparisonOp}
    {δ : Dispatch}

private theorem pair (tail : Bool)
    (left : compile r opts lhs (0::path) cfg false = .ok (.expr x))
    (right : compile r opts rhs (2::path) cfg false = .ok (.expr y)) :
    pieces r opts (category cmp) [lhs,.terminal op,rhs] path cfg tail =
      .ok [.expr x,.word (spelling op),.expr y] := by
  unfold compile at left right
  cases cmp <;> cases tail <;> simp only [pieces,Node.foldChildren,List.zipIdx_cons,
    List.zipIdx_nil,List.mapM_cons,List.mapM_nil] <;> erw [left,right] <;> rfl

private theorem assemble (tail : Bool) {first : Syntax.Part}
    (shape : category cmp = .RelationalExpression ∨ category cmp = .EqualityExpression)
    (ps : pieces r opts (category cmp) [lhs,.terminal op,rhs] path cfg tail =
      .ok [ofPart first,.word (spelling op),.expr y]) :
    compile r opts (.production (category cmp) ts ρ [lhs,.terminal op,rhs]) path cfg tail =
      (do return ofPart (← Syntax.production r cfg opts.legacyCallTargets (category cmp)
          [first,.word (spelling op),.expression y] tail)) := by
  rcases shape with eq|eq <;> rw [eq] at ps ⊢
  all_goals
    conv =>
      lhs; whnf; arg 2
      change pieces r opts _ [lhs,.terminal op,rhs] path cfg tail
      rw [ps]
    cases first <;> rfl

theorem compile_comparison (tail : Bool)
    (word : spelling op = symbol cmp)
    (left : compile r opts lhs (0::path) cfg false = .ok (.expr x))
    (right : compile r opts rhs (2::path) cfg false = .ok (.expr y)) :
    compile r opts (.production (category cmp) ts ρ [lhs,.terminal op,rhs]) path cfg tail =
      .ok (.expr {code := .compare x.code cmp y.code}) := by
  have shape : category cmp = .RelationalExpression ∨ category cmp = .EqualityExpression := by
    cases cmp <;> first | exact .inl rfl | exact .inr rfl
  rw [assemble (first := .expression x) tail shape (pair tail left right),word,compiles]
  rfl

theorem compile_private (tail : Bool) {tok : Token} {children : List Node} {id : JSString}
    (spelled : identifierStringValue (.token .PrivateIdentifier tok children) = some id)
    (word : spelling op = symbol .member)
    (right : compile r opts rhs (2::path) cfg false = .ok (.expr y)) :
    compile r opts (.production .RelationalExpression ts ρ
      [.token .PrivateIdentifier tok children,.terminal op,rhs]) path cfg tail =
      .ok (.expr {code := .privateIn id y.code}) := by
  have name : compile r opts (.token .PrivateIdentifier tok children) (0::path) cfg false =
      .ok (.part (.name id true)) := by
    change (do return ofPart (← Syntax.token r cfg .PrivateIdentifier
      (.token .PrivateIdentifier tok children))) = _
    rw [private_token r cfg _ _ spelled]; rfl
  have ps : pieces r opts (category .member)
      [.token .PrivateIdentifier tok children,.terminal op,rhs] path cfg tail =
        .ok [ofPart (.name id true),.word (spelling op),.expr y] := by
    unfold compile at name right
    cases tail <;> simp only [pieces,Node.foldChildren,List.zipIdx_cons,
      List.zipIdx_nil,List.mapM_cons,List.mapM_nil] <;> erw [name,right] <;> rfl
  have result := assemble (ts := ts) (ρ := ρ) tail (.inl rfl) ps
  rw [word,show category .member = .RelationalExpression from rfl,compiles_private] at result
  exact result

end Ecma262.Runtime.ComparisonAudit
