module

public import Ecma262.Runtime.StatementAudit.BindingPatterns.Identifier
public import Ecma262.Runtime.StatementAudit.BindingPatterns.Values
public import Ecma262.Runtime.ExpressionCoverage.ObjectsProperty
public import Ecma262.Runtime.ExpressionCoverage.Arrays.Grammar
public import Ecma262.Runtime.ArrayLiteralAudit.Translation

@[expose] public section

namespace Ecma262.Runtime.StatementAudit.BindingPatterns
open Grammar ExpressionCoverage
open Bindings (Retained Row)
open SourceAgreement.Localization.Layouts (rows)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {ctx : Context} {x top : Node} {k : NT}

/-- Only computed keys and default initializers demand expression
translation. The other two fields are consequences of the script's
mode and ASI derivation respectively. -/
structure Ready (ctx : Context) (top : Node) : Prop where
  strict : (ctx.cfg.strict || ctx.cfg.moduleGoal) = ctx.cfg.strict
  aligned : Aligned top
  expr : ∀ y, Below top y → Input ctx .AssignmentExpression y → Typed ctx y

def Compiled (ctx : Context) (k : NT) (x : Node) (path : List Nat) : Prop :=
  ∃ part, Patterns.Gives ctx path x (DestructuringAudit.piece part) ∧ Output k x part

theorem leaves (p : Input ctx k x) (kind : k ∈ [.BindingIdentifier,.PropertyName,.Elision,.Initializer])
    (pos : Within top x) (ready : Ready ctx top) (path : List Nat) : Compiled ctx k x path := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl
  · obtain ⟨n,names,done⟩ := identifier p ready.strict pos ready.aligned path
    exact ⟨.part (.name n false),done,.id names⟩
  · obtain ⟨key,done,_⟩ := Objects.propertyOfExpr p pos ready.expr path
    exact ⟨.part (.literal (.propertyName key)),done,.key⟩
  · obtain ⟨_,_,_,rfl⟩ := p.shape
    obtain ⟨i,gap⟩ := Arrays.elision p
    exact ⟨.part (.literal (.elision (i+1))),gap.translate path,.gap⟩
  · obtain ⟨_,_,_,rfl⟩ := p.shape
    obtain ⟨row,m,h⟩ := Patterns.grammar p (by decide) (by decide)
    change row ∈ [_] at m
    cases List.mem_singleton.mp m
    cases h with
    | word _ more =>
      cases more with
      | call rhs tail =>
        cases tail
        have q := Patterns.sub p (by decide) (.tail _ (.head _)) rhs
        obtain ⟨e,done,_⟩ := ready.expr _ (pos.child (.tail _ (.head _))) q (1::path) false
        exact ⟨.part (.expression e),DeclarationAudit.compile_initializer done,.init⟩

end Ecma262.Runtime.StatementAudit.BindingPatterns
