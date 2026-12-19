module

public import Ecma262.Runtime.ExpressionCoverage.ObjectsLiteral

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

theorem computed (p : Input ctx .ComputedPropertyName x)
    (pos : Within top x) (ready : ∀ y, Below top y → Input ctx .AssignmentExpression y → Typed ctx y) (path : List Nat) :
    ∃ key, Gives ctx path x (namePart key) ∧
      Origin ctx.realm (.production .PropertyName a σ [x]) key := by
  obtain ⟨_,_,_,rfl⟩ := p.shape
  obtain ⟨row,m,h⟩ := grammar p (by decide)
  change row ∈ [_] at m
  cases List.mem_singleton.mp m
  cases h with
  | word left more =>
    cases more with
    | call expr more =>
      cases more with
      | word right last =>
        cases last
        have operand := sub p (by decide) (.tail _ (.head _)) expr
        obtain ⟨e,rhs,_⟩ := ready _ (pos.child (.tail _ (.head _))) operand (1::path) false
        exact ⟨_,three (by decide) (word left) rhs (word right) .computed,.computed⟩

theorem propertyOfExpr (p : Input ctx .PropertyName x)
    (pos : Within top x) (ready : ∀ y, Below top y → Input ctx .AssignmentExpression y → Typed ctx y) (path : List Nat) :
    ∃ key, Gives ctx path x (namePart key) ∧ Origin ctx.realm x key := by
  obtain ⟨ts,ρ,_,rfl⟩ := p.shape
  obtain ⟨row,m,h⟩ := grammar p (by decide)
  change row ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h with
    | call token last =>
      cases last
      have input := sub p (by decide) (.head _) token
      obtain ⟨key,build,source⟩ := literal (a := ts) (σ := ρ) (path := 0::path) input
      exact ⟨_,one (by decide) build .name,source⟩
  · cases h with
    | call child last =>
      cases last
      have input := sub p (by decide) (.head _) child
      obtain ⟨key,build,source⟩ := computed (a := ts) (σ := ρ) input
        (pos.child (.head _)).position ready (0::path)
      exact ⟨_,one (by decide) build .name,source⟩

theorem property (p : Input ctx .PropertyName x)
    (pos : Within top x) (ready : Ready ctx top) (path : List Nat) :
    ∃ key, Gives ctx path x (namePart key) ∧ Origin ctx.realm x key :=
  propertyOfExpr p pos ready.expr path

end Ecma262.Runtime.ExpressionCoverage.Objects
