module

public import Ecma262.Runtime.ExpressionCoverage.Member.Common

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Member
open Grammar ScriptSyntax LoopAudit
open StatementAudit.Bindings (Retained Row)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {k j : NT} {x y : Node} {xs ys : List Node}
    {ts us a b d w : Grammar.Stream} {ρ σ : Env} {t : Token} {path : List Nat} {tail : Bool}
    {e f : Syntax.Expr}

open ASI SourceAgreement.Localization Layouts

def kinds := [NT.MemberExpression,.MetaProperty,.NewTarget,.ImportMeta]

def childKinds := [NT.PrimaryExpression,.MemberExpression,.Expression,.MetaProperty,
  .NewTarget,.ImportMeta]

def levels := NT.SuperProperty :: kinds

/-- The property key inside a SuperProperty is the one nested operand
needed here. The assignment target classification is specified for
MemberExpression : SuperProperty and is discharged at that wrapper. -/
structure Ready (ctx : Context) (x : Node) : Prop where
  expr : ∀ y ∈ x.children, ∀ j ∈ childKinds, Input ctx j y → Typed ctx y
  args : ∀ y ∈ x.children, Input ctx .Arguments y → ArgsReady ctx y
  template : ∀ ts ρ xs, Node.production .TemplateLiteral ts ρ xs ∈ x.children →
    ρ .Tagged = true → Input ctx .TemplateLiteral (.production .TemplateLiteral ts ρ xs) →
    TemplateReady ctx (.production .TemplateLiteral ts ρ xs)
  superKey : ∀ y ∈ x.children, Input ctx .SuperProperty y →
    ∀ z ∈ y.children, Input ctx .Expression z → Typed ctx z

theorem grammar (p : Input ctx k (.production k ts ρ xs)) (m : k ∈ levels) :
    ∃ atoms ∈ rows ctx.grammar k, Row ctx.grammar atoms xs ∧
      xs.map tag = atoms.map (symbol ctx.grammar ρ) := by
  have h := p.generated
  generalize eq : Node.production k ts ρ xs = x at h
  cases h with
  | make lic step mask =>
    have syn : LexicalAudit.syntactic k := by
      simp only [levels,kinds,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl|rfl <;> rfl
    obtain ⟨row,mem,f⟩ := layout syn lic
    cases step with
    | unchanged =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact ⟨_,mem,StatementAudit.Bindings.project f (StatementAudit.unchanged _) _,(StatementAudit.preserve_children f (StatementAudit.unchanged _) mask).1⟩
    | production below =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact ⟨_,mem,StatementAudit.Bindings.project f below _,(StatementAudit.preserve_children f below mask).1⟩
    | assignment _ _ context =>
      simp only [levels,kinds,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl|rfl <;> simp [Supplemental.assignmentContext] at context
    | _ => contradiction

theorem valid_child (v : Valid ctx (.production k ts ρ xs)) (m : k ∈ levels)
    (mem : x ∈ xs) : Valid ctx x := by
  apply v.child mem
  intro rest
  simp only [levels,kinds,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl <;>
    cases x <;> generalize ctx.cfg.strict = q <;> cases q <;> rfl

theorem operand (v : Valid ctx (.production .MemberExpression ts ρ xs))
    (mem : x ∈ xs) (sub : Retained ctx.grammar j x) : Input ctx j x :=
  ⟨sub,valid_child v (by decide) mem⟩

theorem Ready.typed (ready : Ready ctx (.production .MemberExpression ts ρ xs))
    (v : Valid ctx (.production .MemberExpression ts ρ xs)) (mem : x ∈ xs)
    (m : j ∈ childKinds) (sub : Retained ctx.grammar j x) : Typed ctx x :=
  ready.expr x mem j m (operand v mem sub)

end Ecma262.Runtime.ExpressionCoverage.Member
