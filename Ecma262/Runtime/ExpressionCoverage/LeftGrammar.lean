module

public import Ecma262.Runtime.ExpressionCoverage.Member.Common

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Left
open Grammar ASI ScriptSyntax LoopAudit SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {k j : NT} {x y : Node} {xs : List Node}
    {ts us w : Stream} {ρ σ : Env} {path : List Nat} {tail : Bool}

def kinds := [NT.LeftHandSideExpression,.NewExpression,.OptionalExpression]
def childKinds := [NT.NewExpression,.CallExpression,.OptionalExpression,.MemberExpression]
def levels := kinds ++ [.OptionalChain]

/-- Only the initial subchain of a continuation belongs to this chain.
Chains inside an argument or a computed key belong to that operand. -/
inductive Prefix : Node → Node → Prop where
  | here {x : Node} : Prefix x x
  | prior {y : Node} {ts us : Stream} {ρ σ : Env} (sub : Prefix (.production .OptionalChain us σ ys) y) :
      Prefix (.production .OptionalChain ts ρ (.production .OptionalChain us σ ys :: rest)) y

theorem Prefix.size_le (edge : Prefix x y) : sizeOf y ≤ sizeOf x := by
  induction edge with
  | here => exact Nat.le_refl _
  | prior _ ih => exact Nat.le_trans ih (by simp; omega)

theorem Prefix.descendant (edge : Prefix x y) : ∃ path, AnnexC.occurrence x path = some y := by
  induction edge with
  | here => exact ⟨[],rfl⟩
  | prior _ ih =>
    obtain ⟨path,h⟩ := ih
    exact ⟨0 :: path,h⟩

structure ChainReady (ctx : Context) (x : Node) : Prop where
  expression : ∀ parent, Prefix x parent → ∀ y ∈ parent.children, Input ctx .Expression y → Typed ctx y
  arguments : ∀ parent, Prefix x parent → ∀ y ∈ parent.children, Input ctx .Arguments y → ArgsReady ctx y

theorem ChainReady.prior (ok : ChainReady ctx
    (.production .OptionalChain ts ρ (.production .OptionalChain us σ ys :: rest))) :
    ChainReady ctx (.production .OptionalChain us σ ys) :=
  ⟨fun _ h => ok.expression _ (.prior h),fun _ h => ok.arguments _ (.prior h)⟩

structure Ready (ctx : Context) (x : Node) : Prop where
  direct : ∀ y ∈ x.children, ∀ j ∈ childKinds, Input ctx j y → Typed ctx y
  chains : ∀ y ∈ x.children, Input ctx .OptionalChain y → ChainReady ctx y

theorem grammar (p : Input ctx k (.production k ts ρ xs)) (m : k ∈ levels) :
    ∃ row ∈ rows ctx.grammar k, Row ctx.grammar row xs := by
  have h := p.generated
  generalize eq : Node.production k ts ρ xs = x at h
  cases h with
  | make lic step mask =>
    simp only [levels,kinds,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
    have syn : LexicalAudit.syntactic k := by rcases m with rfl|rfl|rfl|rfl <;> rfl
    obtain ⟨row,mem,f⟩ := layout syn lic
    refine ⟨_,mem,?_⟩
    cases step with
    | unchanged =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact StatementAudit.Bindings.project f (StatementAudit.unchanged _) _
    | production below =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact StatementAudit.Bindings.project f below _
    | assignment _ _ context =>
      rcases m with rfl|rfl|rfl|rfl <;> simp [Supplemental.assignmentContext] at context
    | _ => contradiction

theorem validChild (p : Input ctx k (.production k ts ρ xs)) (m : k ∈ levels)
    (member : x ∈ xs) : Valid ctx x := by
  refine p.valid.child member ?_
  intro rest
  simp only [levels,kinds,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl <;> cases x <;> generalize ctx.cfg.strict = b <;> cases b <;> rfl

theorem inputChild (p : Input ctx k (.production k ts ρ xs)) (m : k ∈ levels)
    (member : x ∈ xs) (gen : Retained ctx.grammar j x) : Input ctx j x :=
  ⟨gen,validChild p m member⟩

theorem local_valid (p : Input ctx k (.production k ts ρ xs)) (m : k ∈ levels) :
    validExpressionNode ctx.cfg.strict ctx.cfg.moduleGoal ctx.web (.production k ts ρ xs) = true := by
  have mode : StrictMode.mode ctx.cfg.strict (.production k ts ρ xs) = ctx.cfg.strict := by
    simp only [levels,kinds,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl <;> generalize ctx.cfg.strict = b <;> cases b <;> rfl
  have good := p.valid.here
  rw [mode] at good
  exact good.1

end Ecma262.Runtime.ExpressionCoverage.Left
