module

public import Ecma262.Runtime.ExpressionCoverage.Patterns.Build
public import Ecma262.Runtime.ExpressionCoverage.Operands

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Patterns
open Grammar ASI ScriptSyntax SourceAgreement.Localization.Layouts
open StatementAudit.Bindings (Retained Row)

set_option maxRecDepth 12288
set_option maxHeartbeats 2300000

variable {ctx : Context} {x y : Node} {xs : List Node}
    {ts : Grammar.Stream} {ρ : Env} {path : List Nat}

/-- The only external requests are for the two expression categories
inside targets, computed names and initializers. -/
def Ready (ctx : Context) (x : Node) :=
  ∀ y, Below x y → ∀ j ∈ [NT.LeftHandSideExpression,.AssignmentExpression], Input ctx j y → Typed ctx y

def Nested (ctx : Context) (x : Node) :=
  ∀ y, Below x y → Input ctx .AssignmentPattern y → Assignment.Pattern ctx y

theorem descend (ih : Ready ctx x) (m : y ∈ x.children) : Ready ctx y :=
  fun z pos => ih z ((child m).position.below pos)

private theorem bare (h : Supplemental.assignmentContext .DestructuringAssignmentTarget l a r = true) :
    l = [] ∧ r = [] := by
  cases l <;> cases r <;> simp [Supplemental.assignmentContext] at h ⊢

private theorem sole (h : Row c [.call .LeftHandSideExpression args] xs) :
    ∃ x, xs = [x] ∧ (Retained c .LeftHandSideExpression x ∨ Retained c .AssignmentPattern x) := by
  cases h with
  | call left tail => cases tail; exact ⟨_,rfl,.inl left⟩

/-- An ordinary retained row has a LeftHandSideExpression. The only
alternative is the actual supplemental parse on exactly its source span. -/
theorem target_row (p : Input ctx .DestructuringAssignmentTarget
    (.production .DestructuringAssignmentTarget ts ρ xs)) :
    ∃ x, xs = [x] ∧ (Retained ctx.grammar .LeftHandSideExpression x ∨
      Retained ctx.grammar .AssignmentPattern x) := by
  have h := p.generated
  generalize eq : Node.production .DestructuringAssignmentTarget ts ρ xs = x at h
  cases h with
  | make lic step mask =>
    obtain ⟨row,m,fit⟩ := layout (by rfl) lic
    change row ∈ [_] at m
    cases List.mem_singleton.mp m
    cases step with
    | unchanged =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact sole (StatementAudit.Bindings.project fit (StatementAudit.unchanged _) mask)
    | production below =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact sole (StatementAudit.Bindings.project fit below mask)
    | assignment _ _ whereUsed parsed replacement rest =>
      obtain ⟨rfl,rfl⟩ := bare whereUsed
      cases rest
      cases eq
      exact ⟨_,rfl,.inr ((Assignment.before_parse parsed).retained replacement mask)⟩

private theorem ordinary_target (p : Input ctx .DestructuringAssignmentTarget
    (.production .DestructuringAssignmentTarget ts ρ [x]))
    (kind : x.symbol = some .LeftHandSideExpression) :
    assignmentTargetType ctx.cfg.strict ctx.web x = .simple := by
  apply (DestructuringAudit.simple_required x kind _ _ _).mp (valid p.valid (by decide))
  cases h : isDestructuring x with
  | false => rfl
  | true =>
    have complete := p.valid.complete
    unfold fullyRefined at complete
    rw [Node.fold] at complete
    have no := (Bool.and_eq_true_iff.mp complete).1
    rw [DestructuringAudit.nested_request x kind h] at no
    contradiction

/-- Nested patterns can be carried by array rest elements. The final
implication is the stronger constraint imposed only by object rest. -/
theorem target (p : Input ctx .DestructuringAssignmentTarget x) (ih : Ready ctx x) (nestedBelow : Nested ctx x)
    (path : List Nat) :
    ∃ t, Gives ctx path x (.pattern (.target t)) ∧
      ∀ a σ dots, validExpressionNode ctx.cfg.strict ctx.cfg.moduleGoal ctx.web
        (.production .AssignmentRestProperty a σ [dots,x]) = true →
          ∃ e, t = Destructuring.expressionTarget e := by
  obtain ⟨_,_,_,rfl⟩ := p.shape
  obtain ⟨y,rfl,left|nested⟩ := target_row p
  · have input := sub p (by decide) (.head _) left
    obtain ⟨_,_,_,rfl⟩ := input.shape
    obtain ⟨e,code,md⟩ := ih _ (child (.head _)) _ (by decide) input (0::path) false
    have simple : e.target = .simple := by
      rw [md.target,ordinary_target p rfl]
      rfl
    refine ⟨Destructuring.expressionTarget e,built p.valid (by decide) [.part (.expression e)]
      (.cons code .nil) ?_,fun _ _ _ _ => ⟨_,rfl⟩⟩
    change Destructuring.assignmentTarget (.part (.expression e)) = _
    simp [Destructuring.assignmentTarget,simple]
  · have input := sub p (by decide) (.head _) nested
    obtain ⟨_,_,_,rfl⟩ := input.shape
    obtain ⟨a,code⟩ := nestedBelow _ (child (.head _)) input (0::path)
    refine ⟨.assignment a,built p.valid (by decide) [.assignment a] (.cons code .nil) rfl,?_⟩
    intro _ _ _ impossible
    contradiction

theorem rest_property (p : Input ctx .AssignmentRestProperty x) (ih : Ready ctx x) (nestedBelow : Nested ctx x)
    (path : List Nat) :
    ∃ e, Gives ctx path x (.pattern (.rest (Destructuring.expressionTarget e))) := by
  obtain ⟨_,_,_,rfl⟩ := p.shape
  obtain ⟨row,m,sh⟩ := grammar p (by decide) (by decide)
  change row ∈ [_] at m
  cases List.mem_singleton.mp m
  cases sh with
  | word dots tail =>
    cases tail with
    | call body tail =>
      cases tail
      obtain ⟨t,done,guard⟩ := target (sub p (by decide) (.tail _ (.head _)) body)
        (descend ih (.tail _ (.head _)))
        (fun _ pos => nestedBelow _ ((child (.tail _ (.head _))).position.below pos)) (1::path)
      obtain ⟨e,rfl⟩ := guard _ _ _ (valid p.valid (by decide))
      exact ⟨e,built p.valid (by decide)
        [.part (.word [46,46,46]),.target (Destructuring.expressionTarget e)]
        (.word dots (.cons done .nil)) rfl⟩

end Ecma262.Runtime.ExpressionCoverage.Patterns
