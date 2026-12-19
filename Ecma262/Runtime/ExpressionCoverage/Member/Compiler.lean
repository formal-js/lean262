module

public import Ecma262.Runtime.ExpressionCoverage.Member.Grammar

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Member
open Grammar ScriptSyntax LoopAudit
open StatementAudit.Bindings (Retained Row)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {k j : NT} {x y : Node} {xs ys : List Node}
    {ts us a b d w : Grammar.Stream} {ρ σ : Env} {t : Token} {path : List Nat} {tail : Bool}
    {e f : Syntax.Expr}

theorem single_member
    (arg : compile ctx.realm ctx.opts x (0::path) ctx.cfg tail = .ok (.expr e)) :
    compile ctx.realm ctx.opts (.production .MemberExpression ts ρ [x]) path ctx.cfg tail =
      .ok (.expr e) := by
  have parts : pieces ctx.realm ctx.opts .MemberExpression [x] path ctx.cfg tail = .ok [.expr e] := by
    unfold compile at arg
    cases tail <;> simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,
      List.mapM_cons,List.mapM_nil] <;> erw [arg] <;> rfl
  conv =>
    lhs; whnf; arg 2
    change pieces ctx.realm ctx.opts .MemberExpression [x] path ctx.cfg tail
    rw [parts]
  rfl

variable {ν : Env} {zs : List Node}

theorem computed (opening : spelling a = [91]) (closing : spelling b = [93])
    (obj : Typed ctx (.production .MemberExpression w ν zs)) (key : Typed ctx (.production .Expression us σ ys)) :
    Typed ctx (.production .MemberExpression ts ρ [(.production .MemberExpression w ν zs),.terminal a,
      .production .Expression us σ ys,.terminal b]) := by
  intro path tail
  obtain ⟨e,l,_⟩ := obj (0::path) false
  obtain ⟨f,r,_⟩ := key (2::path) false
  have parts : pieces ctx.realm ctx.opts .MemberExpression [(.production .MemberExpression w ν zs),.terminal a,
      .production .Expression us σ ys,.terminal b] path ctx.cfg tail =
      .ok [.expr e,.word [91],.expr f,.word [93]] := by
    unfold compile at l r
    rw [← opening,← closing]
    cases tail <;> simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,
      List.mapM_cons,List.mapM_nil] <;> erw [l,r] <;> rfl
  conv =>
    enter [1,e,1,1]; whnf; arg 2
    change pieces ctx.realm ctx.opts .MemberExpression [(.production .MemberExpression w ν zs),.terminal a,
      .production .Expression us σ ys,.terminal b] path ctx.cfg tail
    rw [parts]
  exact ⟨_,rfl,⟨rfl,rfl,rfl⟩⟩

theorem publicAccess (dot : spelling a = [46]) (obj : Typed ctx (.production .MemberExpression w ν zs))
    (ok : Valid ctx (.token .IdentifierName t ys)) :
    Typed ctx (.production .MemberExpression ts ρ [.production .MemberExpression w ν zs,
      .terminal a,.token .IdentifierName t ys]) := by
  intro path tail
  obtain ⟨e,l,_⟩ := obj (0::path) false
  obtain ⟨units,r⟩ := publicName ok (2::path) false
  have parts : pieces ctx.realm ctx.opts .MemberExpression [.production .MemberExpression w ν zs,
      .terminal a,.token .IdentifierName t ys] path ctx.cfg tail =
      .ok [.expr e,.word [46],.part (Syntax.publicName units)] := by
    unfold compile at l r
    rw [← dot]
    cases tail <;> simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,
      List.mapM_cons,List.mapM_nil] <;> erw [l,r] <;> rfl
  conv =>
    enter [1,e,1,1]; whnf; arg 2
    change pieces ctx.realm ctx.opts .MemberExpression [.production .MemberExpression w ν zs,
      .terminal a,.token .IdentifierName t ys] path ctx.cfg tail
    rw [parts]
  generalize hn : Syntax.publicName units = n
  unfold Syntax.publicName at hn
  split at hn <;> subst n <;> exact ⟨_,rfl,⟨rfl,rfl,rfl⟩⟩

theorem privateAccess (dot : spelling a = [46]) (obj : Typed ctx (.production .MemberExpression w ν zs))
    (ok : Valid ctx (.token .PrivateIdentifier t ys)) :
    Typed ctx (.production .MemberExpression ts ρ [.production .MemberExpression w ν zs,
      .terminal a,.token .PrivateIdentifier t ys]) := by
  intro path tail
  obtain ⟨e,l,_⟩ := obj (0::path) false
  obtain ⟨name,r⟩ := privateName ok (2::path) false
  have parts : pieces ctx.realm ctx.opts .MemberExpression [.production .MemberExpression w ν zs,
      .terminal a,.token .PrivateIdentifier t ys] path ctx.cfg tail =
      .ok [.expr e,.word [46],.part (.name name true)] := by
    unfold compile at l r
    rw [← dot]
    cases tail <;> simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,
      List.mapM_cons,List.mapM_nil] <;> erw [l,r] <;> rfl
  conv =>
    enter [1,e,1,1]; whnf; arg 2
    change pieces ctx.realm ctx.opts .MemberExpression [.production .MemberExpression w ν zs,
      .terminal a,.token .PrivateIdentifier t ys] path ctx.cfg tail
    rw [parts]
  exact ⟨_,rfl,⟨rfl,rfl,rfl⟩⟩

theorem tagged (obj : Typed ctx (.production .MemberExpression w ν zs))
    (ready : TemplateReady ctx (.production .TemplateLiteral us σ ys)) :
    Typed ctx (.production .MemberExpression ts ρ [.production .MemberExpression w ν zs,
      .production .TemplateLiteral us σ ys]) := by
  intro path tail
  obtain ⟨e,l,_⟩ := obj (0::path) false
  obtain ⟨subs,r⟩ := ready (1::path)
  have parts : pieces ctx.realm ctx.opts .MemberExpression [.production .MemberExpression w ν zs,
      .production .TemplateLiteral us σ ys] path ctx.cfg tail =
      .ok [.expr e,.template (1::path) (.production .TemplateLiteral us σ ys) subs] := by
    unfold compile at l r
    cases tail <;> simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,
      List.mapM_cons,List.mapM_nil] <;> erw [l,r] <;> rfl
  conv =>
    enter [1,e,1,1]; whnf; arg 2
    change pieces ctx.realm ctx.opts .MemberExpression [.production .MemberExpression w ν zs,
      .production .TemplateLiteral us σ ys] path ctx.cfg tail
    rw [parts]
  exact ⟨_,rfl,⟨rfl,rfl,rfl⟩⟩

theorem construct (kw : spelling a = [110,101,119])
    (obj : Typed ctx (.production .MemberExpression w ν zs))
    (ready : ArgsReady ctx (.production .Arguments us σ ys)) :
    Typed ctx (.production .MemberExpression ts ρ [.terminal a,.production .MemberExpression w ν zs,
      .production .Arguments us σ ys]) := by
  intro path tail
  obtain ⟨e,l,_⟩ := obj (1::path) false
  obtain ⟨items,r⟩ := ready (2::path)
  have parts : pieces ctx.realm ctx.opts .MemberExpression [.terminal a,
      .production .MemberExpression w ν zs,.production .Arguments us σ ys] path ctx.cfg tail =
      .ok [.word [110,101,119],.expr e,.part (.arguments items)] := by
    unfold compile at l r
    rw [← kw]
    cases tail <;> simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,
      List.mapM_cons,List.mapM_nil] <;> erw [l,r] <;> rfl
  conv =>
    enter [1,e,1,1]; whnf; arg 2
    change pieces ctx.realm ctx.opts .MemberExpression [.terminal a,
      .production .MemberExpression w ν zs,.production .Arguments us σ ys] path ctx.cfg tail
    rw [parts]
  exact ⟨_,rfl,⟨rfl,rfl,rfl⟩⟩

end Ecma262.Runtime.ExpressionCoverage.Member
