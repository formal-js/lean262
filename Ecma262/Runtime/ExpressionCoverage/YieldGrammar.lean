module

public import Ecma262.Runtime.ExpressionCoverage.Typed

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Yield
open Grammar ASI ScriptSyntax LoopAudit SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {c : Config} {ctx : Context} {k : NT} {x y : Node} {xs : List Node}
    {ts us w star : Stream} {ρ σ : Env} {path : List Nat} {tail : Bool} {e : Syntax.Expr}

def Ready (ctx : Context) (x : Node) :=
  ∀ y ∈ x.children, Input ctx .AssignmentExpression y → Typed ctx y

inductive Form (c : Config) : NT → List Node → Prop
  | bare (keyword : spelling token = [121,105,101,108,100]) :
      Form c .YieldExpression [.terminal token]
  | direct (keyword : spelling token = [121,105,101,108,100])
      (operand : Retained c .AssignmentExpression rhs) :
      Form c .YieldExpression [.terminal token,rhs]
  | delegate (keyword : spelling token = [121,105,101,108,100]) (op : spelling asterisk = [42])
      (operand : Retained c .AssignmentExpression rhs) :
      Form c .YieldExpression [.terminal token,.terminal asterisk,rhs]
  | init (eq : spelling equals = [61]) (operand : Retained c .AssignmentExpression rhs) :
      Form c .Initializer [.terminal equals,rhs]

theorem forms (kind : k = .YieldExpression ∨ k = .Initializer)
    (m : row ∈ rows c k) (h : Row c row xs) : Form c k xs := by
  rcases kind with rfl|rfl
  · change row ∈ [_,_,_] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · cases h with | word kw last => cases last; exact .bare kw
    · cases h with | word kw rest =>
        cases rest with | call expr last => cases last; exact .direct kw expr
    · cases h with | word kw rest =>
        cases rest with | word sym rest =>
          cases rest with | call expr last => cases last; exact .delegate kw sym expr
  · change row ∈ [_] at m
    cases List.mem_singleton.mp m
    cases h with | word eq rest =>
      cases rest with | call expr last => cases last; exact .init eq expr

theorem grammar (p : Input ctx k (.production k ts ρ xs))
    (kind : k = .YieldExpression ∨ k = .Initializer) : Form ctx.grammar k xs := by
  have h := p.generated
  generalize eq : Node.production k ts ρ xs = x at h
  cases h with
  | make lic step mask =>
    have syn : LexicalAudit.syntactic k := by rcases kind with rfl|rfl <;> rfl
    obtain ⟨row,mem,f⟩ := layout syn lic
    cases step with
    | unchanged =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact forms kind mem (StatementAudit.Bindings.project f (StatementAudit.unchanged _) _)
    | production below =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact forms kind mem (StatementAudit.Bindings.project f below _)
    | assignment _ _ context =>
      rcases kind with rfl|rfl <;> simp [Supplemental.assignmentContext] at context
    | _ => rcases kind with h|h <;> contradiction

theorem operand (p : Input ctx k (.production k ts ρ xs)) (kind : k = .YieldExpression ∨ k = .Initializer)
    (mem : x ∈ xs) (generated : Retained ctx.grammar .AssignmentExpression x) :
    Input ctx .AssignmentExpression x := by
  refine ⟨generated,p.valid.child mem ?_⟩
  intro rest
  rcases kind with rfl|rfl <;> cases x <;> generalize ctx.cfg.strict = b <;> cases b <;> rfl

end Ecma262.Runtime.ExpressionCoverage.Yield
