module

public import Ecma262.Runtime.TailPositionAuditFlags
public import Ecma262.Runtime.CallAudit
public import Ecma262.Runtime.OptionalAudit.Translation
public import Ecma262.Runtime.TemplateAudit.Tagged
public import Ecma262.Runtime.ClassAudit.Scopes

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.TailPositionAudit
open Grammar Tail ScriptSyntax LoopAudit ReferenceRecords

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r : Realm} {opts : ScriptSyntax.Options} {cfg : Config}
    {root x y fn args tag literal : Node} {site path : List Nat} {s : Cursor}
    {ts us vs : Grammar.Stream} {ρ σ τ : Env} {xs ys zs : List Node} {nt : NT}
    {origin : StrictOrigin} {e : Syntax.Expr} {items : List IR.Arg}
    {subs : List IR.Exp} {δ : Dispatch}

private theorem two {a b : Piece} (tail : Bool)
    (kind : nt ∈ [NT.CallExpression,.MemberExpression,.CallMemberExpression,
       .CoverCallExpressionAndAsyncArrowHead])
    (left : compile r opts x (0::site) cfg false = .ok a)
    (right : compile r opts y (1::site) cfg false = .ok b) :
    pieces r opts nt [x,y] site cfg tail = .ok [a,b] := by
  unfold compile at left right
  simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl
  all_goals
    cases tail <;> simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,
      List.mapM_cons,List.mapM_nil] <;> erw [left,right] <;> rfl

private theorem arguments {tail : Bool}
    (kind : nt ∈ [NT.CallExpression,.CallMemberExpression,.CoverCallExpressionAndAsyncArrowHead])
    (left : compile r opts fn (0::site) cfg false = .ok (.expr e))
    (right : compile r opts args (1::site) cfg false = .ok (.part (.arguments items))) :
    compile r opts (.production nt ts ρ [fn,args]) site cfg tail =
      .ok (.expr (CallAudit.translated r cfg opts.legacyCallTargets tail e items)) := by
  have parts := two tail (nt := nt) (by simp at kind ⊢;grind) left right
  simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl
  all_goals
    conv =>
      lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
      change pieces r opts _ [fn,args] site cfg tail
      rw [parts]
    rfl

private theorem wrapper {tail : Bool}
    (compiled : compile r opts x (0::site) cfg tail = .ok (.expr e)) :
    compile r opts (.production .CallExpression ts ρ [x]) site cfg tail =
      .ok (.expr e) := by
  have parts : pieces r opts .CallExpression [x] site cfg tail = .ok [.expr e] := by
    unfold compile at compiled
    cases tail <;> simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,
      List.mapM_cons,List.mapM_nil] <;> erw [compiled] <;> rfl
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
    change pieces r opts _ [x] site cfg tail
    rw [parts]
  rfl

/-- A call on a member is queried at its enclosing CallExpression,
even though the compiler emits it at the covered or supplemental child.
The callee and the arguments always compile in non-tail position. -/
theorem covered (kind : nt = .CallMemberExpression ∨ nt = .CoverCallExpressionAndAsyncArrowHead)
    (seen : visit origin root path = some
      (.production .CallExpression ts ρ [.production nt us σ [fn,args]],s))
    (left : compile r opts fn (0::0::site) cfg false = .ok (.expr e))
    (right : compile r opts args (1::0::site) cfg false = .ok (.part (.arguments items))) :
    ∃ result : Syntax.Expr, compile r opts
      (.production .CallExpression ts ρ [.production nt us σ [fn,args]]) site cfg s.tail =
        .ok (.expr result) ∧
      run δ (result.eval r) = CallAudit.valueResult (CallAudit.call δ r cfg.strict
        (isInTailPosition origin root path) (e.eval r) (argumentListEvaluation r (IR.Arg.denoteAll r items))) := by
  rw [flag seen (by rcases kind with rfl|rfl <;> rfl)]
  exact ⟨_,wrapper (arguments (by rcases kind with rfl|rfl <;> decide) left right),
    CallAudit.run_evaluate _⟩

/-- The recursive call alternative forwards only the outer address.
Its callee cannot produce an environment binding, so direct eval is
excluded by the usual CallExpression result invariant. -/
theorem recursive
    (seen : visit origin root path = some (.production .CallExpression ts ρ
      [.production .CallExpression us σ ys,.production .Arguments vs τ zs],s))
    (left : compile r opts (.production .CallExpression us σ ys)
      (0::site) cfg false = .ok (.expr e))
    (right : compile r opts (.production .Arguments vs τ zs)
      (1::site) cfg false = .ok (.part (.arguments items)))
    (shape : CallAudit.Returns δ (e.eval r) CallAudit.CallResult) :
    ∃ result : Syntax.Expr, compile r opts (.production .CallExpression ts ρ
        [.production .CallExpression us σ ys,.production .Arguments vs τ zs]) site cfg s.tail =
        .ok (.expr result) ∧
      run δ (result.eval r) = CallAudit.valueResult (followed (run δ (e.eval r)) fun source =>
        followed (valueOf δ r source) fun value =>
          CallAudit.ordinary δ value source (argumentListEvaluation r (IR.Arg.denoteAll r items))
            (isInTailPosition origin root path)) := by
  rw [flag seen rfl]
  exact ⟨_,arguments (by decide) left right,CallAudit.chained shape⟩

/-- Both tag forms evaluate the tag before fetching the template object
and substitutions. The release decision at handoff is the decision at
the entire tag occurrence, never one of the substitutions. -/
theorem tagged (kind : nt = .CallExpression ∨ nt = .MemberExpression)
    (seen : visit origin root path = some (.production nt ts ρ
      [.production nt us σ ys,.production .TemplateLiteral vs τ zs],s))
    (left : compile r opts (.production nt us σ ys) (0::site) cfg false = .ok (.expr e))
    (right : compile r opts (.production .TemplateLiteral vs τ zs) (1::site) cfg false =
        .ok (.template (1::site) (.production .TemplateLiteral vs τ zs) subs)) :
    ∃ result : Syntax.Expr, compile r opts (.production nt ts ρ
        [.production nt us σ ys,.production .TemplateLiteral vs τ zs]) site cfg s.tail =
        .ok (.expr result) ∧
      run δ (result.eval r) = followed ClassAudit.current (fun ctx =>
        CallAudit.valueResult (TemplateAudit.callTag δ r (e.eval r)
          (LiteralBounds.getTemplateObject r ⟨ctx.templateRoot,1::site⟩
            (.production .TemplateLiteral vs τ zs)) (subs.map (·.denote r))
          (isInTailPosition origin root path))) := by
  rw [flag seen (by rcases kind with rfl|rfl <;> rfl)]
  let tail := isInTailPosition origin root path
  refine ⟨{code := .taggedTemplate e.code (1::site) (.production .TemplateLiteral vs τ zs) subs tail},
    ?_,?_⟩
  · have parts := two tail (nt := nt) (by rcases kind with rfl|rfl <;> decide) left right
    rcases kind with rfl|rfl
    all_goals
      conv =>
        lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
        change pieces r opts _ _ site cfg tail
        rw [Node.children,parts]
      rfl
  · change run δ (do
      let place := TemplateSite.mk (← currentContext).templateRoot (1::site)
      LiteralBounds.taggedTemplate r (e.eval r) place (.production .TemplateLiteral vs τ zs)
        (IR.Code.denoteAll r subs) tail) = _
    simp only [IR.Code.denoteAll_eq,Bind.bind,run_bind,ClassAudit.run_current]
    congr 1
    funext ctx
    exact TemplateAudit.apply_iff _

/-- In the initial optional-call form the query labels the newly
created ChainStep. The guard still short-circuits before evaluating its
arguments when the base is nullish. -/
theorem optional_first {w : Grammar.Stream} (spell : spelling w = [63,46])
    (seen : visit origin root path = some (.production .OptionalChain ts ρ
      [.terminal w,.production .Arguments vs τ zs],s))
    (right : compile r opts (.production .Arguments vs τ zs)
      (1::site) cfg false = .ok (.part (.arguments items))) :
    compile r opts (.production .OptionalChain ts ρ
      [.terminal w,.production .Arguments vs τ zs]) site cfg s.tail =
      .ok (.part (.chain (.call items (isInTailPosition origin root path)) [] false)) := by
  rw [flag seen rfl]
  exact OptionalAudit.Suffix.translates
    (.call (prev := none) (tail := isInTailPosition origin root path) right)
    (OptionalAudit.terminal spell)

/-- The earlier suffixes of a continued chain have a false seed. Only
the last appended call can receive a true tail bit. -/
theorem optional_more {prev : OptionalAudit.Code}
    (seen : visit origin root path = some (.production .OptionalChain ts ρ
      [.production .OptionalChain us σ ys,.production .Arguments vs τ zs],s))
    (left : compile r opts (.production .OptionalChain us σ ys)
      (0::site) cfg false = .ok prev.piece)
    (right : compile r opts (.production .Arguments vs τ zs)
      (1::site) cfg false = .ok (.part (.arguments items))) :
    compile r opts (.production .OptionalChain ts ρ
      [.production .OptionalChain us σ ys,.production .Arguments vs τ zs]) site cfg s.tail =
      .ok (.part (.chain prev.first (prev.rest ++ [.call items (isInTailPosition origin root path)])
        false)) := by
  rw [flag seen rfl]
  exact OptionalAudit.Suffix.translates
    (.call (prev := some prev) (tail := isInTailPosition origin root path) right) left

end Ecma262.Runtime.TailPositionAudit
