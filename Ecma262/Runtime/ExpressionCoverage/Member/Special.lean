module

public import Ecma262.Runtime.ExpressionCoverage.Member.Compiler

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Member
open Grammar ScriptSyntax LoopAudit
open StatementAudit.Bindings (Retained Row)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {k j : NT} {x y : Node} {xs ys : List Node}
    {ts us a b d w : Grammar.Stream} {ρ σ : Env} {t : Token} {path : List Nat} {tail : Bool}
    {e f : Syntax.Expr}

/-- SuperProperty produces a simple reference. The static semantics use
this result at the enclosing MemberExpression production. -/
def SuperTyped (ctx : Context) (x : Node) :=
  ∀ path tail, ∃ e, compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.expr e) ∧
    e.target = .simple ∧ e.privateRef = false ∧ e.identifier = none ∧
    e.oversizedIdentifier = none ∧ e.isIdentifierRef = false

theorem superComputed (kw : spelling a = [115,117,112,101,114])
    (opening : spelling b = [91]) (closing : spelling d = [93])
    (key : Typed ctx (.production .Expression us σ ys)) :
    SuperTyped ctx (.production .SuperProperty ts ρ [.terminal a,.terminal b,
      .production .Expression us σ ys,.terminal d]) := by
  intro path tail
  obtain ⟨f,r,_⟩ := key (2::path) false
  have parts : pieces ctx.realm ctx.opts .SuperProperty [.terminal a,.terminal b,
      .production .Expression us σ ys,.terminal d] path ctx.cfg tail =
      .ok [.word [115,117,112,101,114],.word [91],.expr f,.word [93]] := by
    unfold compile at r
    rw [← kw,← opening,← closing]
    cases tail <;> simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,
      List.mapM_cons,List.mapM_nil] <;> erw [r] <;> rfl
  conv =>
    enter [1,e,1,1]; whnf; arg 2
    change pieces ctx.realm ctx.opts .SuperProperty [.terminal a,.terminal b,
      .production .Expression us σ ys,.terminal d] path ctx.cfg tail
    rw [parts]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem superPublic (kw : spelling a = [115,117,112,101,114]) (dot : spelling b = [46])
    (ok : Valid ctx (.token .IdentifierName t ys)) :
    SuperTyped ctx (.production .SuperProperty ts ρ [.terminal a,.terminal b,
      .token .IdentifierName t ys]) := by
  intro path tail
  obtain ⟨units,r⟩ := publicName ok (2::path) false
  have parts : pieces ctx.realm ctx.opts .SuperProperty [.terminal a,.terminal b,
      .token .IdentifierName t ys] path ctx.cfg tail =
      .ok [.word [115,117,112,101,114],.word [46],.part (Syntax.publicName units)] := by
    unfold compile at r
    rw [← kw,← dot]
    cases tail <;> simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,
      List.mapM_cons,List.mapM_nil] <;> erw [r] <;> rfl
  conv =>
    enter [1,e,1,1]; whnf; arg 2
    change pieces ctx.realm ctx.opts .SuperProperty [.terminal a,.terminal b,
      .token .IdentifierName t ys] path ctx.cfg tail
    rw [parts]
  generalize hn : Syntax.publicName units = n
  unfold Syntax.publicName at hn
  split at hn <;> subst n <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem superProperty (p : Input ctx .SuperProperty x)
    (children : ∀ z ∈ x.children, Input ctx .Expression z → Typed ctx z) : SuperTyped ctx x := by
  obtain ⟨ts,ρ,xs,rfl⟩ := p.shape
  obtain ⟨row,m,h,_⟩ := grammar p (by decide)
  change row ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h with | word kw h =>
    cases h with | word opening h =>
    cases h with | call sub h =>
    cases h with | word closing h =>
    cases h
    exact superComputed kw opening closing (children _ (.tail _ (.tail _ (.head _)))
      ⟨sub,valid_child p.valid (by decide) (.tail _ (.tail _ (.head _)))⟩)
  · cases h with | word kw h =>
    cases h with | word dot h =>
    cases h with | token h =>
    cases h
    exact superPublic kw dot (valid_child p.valid (by decide) (.tail _ (.tail _ (.head _))))

theorem super_as_member (key : SuperTyped ctx (.production .SuperProperty us σ ys)) :
    Typed ctx (.production .MemberExpression ts ρ [.production .SuperProperty us σ ys]) := by
  intro path tail
  obtain ⟨e,h,target,priv,id,over,ref⟩ := key (0::path) tail
  refine ⟨e,single_member h,target,?_,ref⟩
  rw [priv,id,over]
  rfl

theorem newTarget (ctx : Context) :
    Typed ctx (.production .NewTarget ts ρ [.terminal a,.terminal b,.terminal d]) := by
  intro path tail
  exact ⟨_,rfl,⟨rfl,rfl,rfl⟩⟩

theorem importMeta (ok : ctx.cfg.moduleGoal = true) :
    Typed ctx (.production .ImportMeta ts ρ [.terminal a,.terminal b,.terminal d]) := by
  intro path tail
  rcases ctx with ⟨r,opts,g,⟨annex,moduleGoal,strict,unicode,named,count⟩⟩
  change moduleGoal = true at ok
  subst moduleGoal
  exact ⟨_,rfl,⟨rfl,rfl,rfl⟩⟩

theorem meta_single (arg : compile ctx.realm ctx.opts x (0::path) ctx.cfg false = .ok (.expr e)) :
    compile ctx.realm ctx.opts (.production .MetaProperty ts ρ [x]) path ctx.cfg tail =
      .ok (.expr e) := by
  have parts : pieces ctx.realm ctx.opts .MetaProperty [x] path ctx.cfg tail = .ok [.expr e] := by
    unfold compile at arg
    cases tail <;> simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,
      List.mapM_cons,List.mapM_nil] <;> erw [arg] <;> rfl
  conv =>
    lhs; whnf; arg 2
    change pieces ctx.realm ctx.opts .MetaProperty [x] path ctx.cfg tail
    rw [parts]
  rfl

theorem metaProperty (m : k = .NewTarget ∨ k = .ImportMeta)
    (arg : Typed ctx (.production k us σ ys)) :
    Typed ctx (.production .MetaProperty ts ρ [.production k us σ ys]) := by
  intro path tail
  obtain ⟨e,h,md⟩ := arg (0::path) false
  refine ⟨e,meta_single h,?_⟩
  rcases m with rfl | rfl <;> cases ys with
  | nil => exact ⟨md.target,md.deletion,md.identifier⟩
  | cons a as => cases as <;> exact ⟨md.target,md.deletion,md.identifier⟩

theorem meta_as_member (arg : Typed ctx (.production .MetaProperty us σ ys)) :
    Typed ctx (.production .MemberExpression ts ρ [.production .MetaProperty us σ ys]) := by
  intro path tail
  obtain ⟨e,h,md⟩ := arg (0::path) tail
  refine ⟨e,single_member h,?_⟩
  cases ys with
  | nil => exact ⟨md.target,md.deletion,md.identifier⟩
  | cons a as => cases as <;> exact ⟨md.target,md.deletion,md.identifier⟩

end Ecma262.Runtime.ExpressionCoverage.Member
