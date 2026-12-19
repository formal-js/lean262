module

public import Ecma262.Runtime.ExpressionCoverage.ObjectsGrammar

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Objects
open Grammar ASI ScriptSyntax LoopAudit SourceAgreement.Localization.Layouts
open StatementAudit.Bindings (Retained Row)
open ObjectLiteralAudit (Origin Entry SourceList symbols Build namePart itemPart listPart)
open LiteralObjects

set_option maxRecDepth 12288
set_option maxHeartbeats 2200000

variable {c : Config} {ctx : Context} {k j : NT} {x y z top : Node} {xs ys : List Node}
    {ts us a b w : Stream} {ρ σ : Env} {path : List Nat} {tail : Bool} {e : Syntax.Expr}
    {d : IR.Property} {ds : List IR.Property} {name : IR.PropName}

variable {v₁ v₂ v₃ v₄ : Piece} {out : Syntax.Translation Piece}

abbrev Gives (ctx : Context) (path : List Nat) (x : Node) (v : Piece) :=
  compile ctx.realm ctx.opts x path ctx.cfg false = .ok v

theorem word {text : List Nat} (correct : spelling w = text) : Gives ctx path (.terminal w) (.word text) := by
  subst text
  rfl

theorem no_tail (m : k ∈ symbols) (xs : List Node) (i : Nat) : Tail.child k xs i = false := by
  simp only [symbols,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Tail.child] <;> split <;> rfl

theorem not_if (m : k ∈ symbols) : (k == NT.IfStatement) = false := by
  rw [beq_eq_false_iff_ne]
  rintro rfl
  contradiction

theorem one (m : k ∈ symbols)
    (h0 : Gives ctx (0::path) x v₁)
    (build : Build k [v₁] out) :
    compile ctx.realm ctx.opts (.production k ts ρ [x]) path ctx.cfg tail = out := by
  refine (ObjectLiteralAudit.compile_at _ m ?_).trans (ObjectLiteralAudit.built build)
  unfold Gives compile at h0
  simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil,
    no_tail m,Bool.and_false,Bool.false_and,not_if m,h0]
  rfl

theorem two (m : k ∈ symbols)
    (h0 : Gives ctx (0::path) x v₁)
    (h1 : Gives ctx (1::path) y v₂)
    (build : Build k [v₁,v₂] out) :
    compile ctx.realm ctx.opts (.production k ts ρ [x,y]) path ctx.cfg tail = out := by
  refine (ObjectLiteralAudit.compile_at _ m ?_).trans (ObjectLiteralAudit.built build)
  unfold Gives compile at h0 h1
  simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil,
    no_tail m,Bool.and_false,Bool.false_and,not_if m,h0,h1]
  rfl

theorem three (m : k ∈ symbols)
    (h0 : Gives ctx (0::path) x v₁)
    (h1 : Gives ctx (1::path) y v₂)
    (h2 : Gives ctx (2::path) z v₃)
    (build : Build k [v₁,v₂,v₃] out) :
    compile ctx.realm ctx.opts (.production k ts ρ [x,y,z]) path ctx.cfg tail = out := by
  refine (ObjectLiteralAudit.compile_at _ m ?_).trans (ObjectLiteralAudit.built build)
  unfold Gives compile at h0 h1 h2
  simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil,
    no_tail m,Bool.and_false,Bool.false_and,not_if m,h0,h1,h2]
  rfl

theorem four (m : k ∈ symbols)
    (h0 : Gives ctx (0::path) x v₁)
    (h1 : Gives ctx (1::path) y v₂)
    (h2 : Gives ctx (2::path) z v₃)
    (h3 : Gives ctx (3::path) q v₄)
    (build : Build k [v₁,v₂,v₃,v₄] out) :
    compile ctx.realm ctx.opts (.production k ts ρ [x,y,z,q]) path ctx.cfg tail = out := by
  refine (ObjectLiteralAudit.compile_at _ m ?_).trans (ObjectLiteralAudit.built build)
  unfold Gives compile at h0 h1 h2 h3
  simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil,
    no_tail m,Bool.and_false,Bool.false_and,not_if m,h0,h1,h2,h3]
  rfl


end Ecma262.Runtime.ExpressionCoverage.Objects
