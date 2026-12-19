module

public import Ecma262.Runtime.ExpressionCoverage.Typed

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Assignment
open Grammar ASI SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained)
open AssignmentAudit (Form Op Operator)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {c : Config} {x y z : Node} {ts rest : Grammar.Stream} {ρ : Env}
    {xs : List Node} {nt : NT}

def kinds : List NT :=
  [.ConditionalExpression,.YieldExpression,.ArrowFunction,.AsyncArrowFunction,
    .LeftHandSideExpression,.AssignmentExpression]

inductive Before (c : Config) (nt : NT) : Node → Prop
  | production {ρ : Env} {ts rest : Stream} {xs : List Node} (license : Licensed c nt ρ ts rest xs) : Before c nt (.production nt ts ρ xs)

theorem Before.retained (h : Before c nt x) (step : Refines c x y) (mask : List Bool) :
    Retained c nt (restoreSpans mask y) := by
  cases h with
  | production license => exact .make license step _

theorem before_parse (d : Parse c nt args ts) : Before c nt (root d) := by
  cases d with
  | call m en sub check t =>
    cases t
    simp only [root,List.append_nil]
    exact .production ⟨_,m,en,check,sub,rfl⟩

inductive SourceForm (c : Config) : List Node → Prop
  | inherited {x : Node} (kind : k ∈ kinds) (sub : Before c k x) : SourceForm c [x]
  | store (shape : Form lhs op rhs kind)
      (left : Before c .LeftHandSideExpression lhs)
      (right : Before c .AssignmentExpression rhs) :
      SourceForm c [lhs,op,rhs]

private theorem compound (h : Licensed c .AssignmentOperator ρ ts rest xs) :
    ∃ b, Operator (.compound b) (.production .AssignmentOperator ts ρ xs) := by
  obtain ⟨rule,m,_,_,d,rfl⟩ := h
  rw [(OperatorsAudit.compound_rules c).1] at m
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp m
  generalize ts ++ rest = input at d
  cases d with
  | word eq t =>
    cases t
    exact ⟨b,.compound b (by simpa [spelling,Op.word] using eq)⟩

private theorem terminal (h : Fits c ρ [.word w,.call .AssignmentExpression args] xs)
    (l : Before c .LeftHandSideExpression x)
    (sym : ∀ op, spelling op = w → Operator kind (.terminal op)) :
    SourceForm c (x :: xs) := by
  cases h with
  | word token t =>
    cases t with
    | call _ r t =>
      cases t
      cases l with
      | production lic =>
        exact .store ⟨rfl,sym _ (by simp [spelling]),rfl⟩ (.production lic) (.production r)

theorem forms (p : Licensed c .AssignmentExpression ρ ts rest xs) : SourceForm c xs := by
  obtain ⟨row,m,h⟩ := layout rfl p
  change row ∈ [_,_,_,_,_,_,_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    cases h
    rename_i sub t
  · cases t; exact .inherited (k := .ConditionalExpression) (by decide) (.production sub)
  · cases t; exact .inherited (k := .YieldExpression) (by decide) (.production sub)
  · cases t; exact .inherited (k := .ArrowFunction) (by decide) (.production sub)
  · cases t; exact .inherited (k := .AsyncArrowFunction) (by decide) (.production sub)
  · exact terminal t (.production sub) (fun _ eq => .plain eq)
  · cases t with
    | call _ middle more =>
      obtain ⟨b,op⟩ := compound middle
      cases more with
      | call _ right t =>
        cases t
        exact .store ⟨rfl,op,rfl⟩ (.production sub) (.production right)
  · exact terminal t (.production sub) (fun _ eq => .logical .and eq)
  · exact terminal t (.production sub) (fun _ eq => .logical .or eq)
  · exact terminal t (.production sub) (fun _ eq => .logical .coalesce eq)

theorem single (h : Refines c (.production .AssignmentExpression ts ρ xs) z)
    (eq : xs = [x]) : ∃ y, z = .production .AssignmentExpression ts ρ [y] ∧ Refines c x y := by
  cases h with
  | unchanged => subst xs; exact ⟨_,rfl,.unchanged⟩
  | production kids =>
    subst xs
    cases kids with
    | cons l t => cases t; exact ⟨_,rfl,l⟩
  | @assignment _ before after _ _ _ _ _ _ site =>
    cases before with
    | cons => simp [Supplemental.assignmentContext] at site
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at eq
      obtain ⟨_,rfl⟩ := eq
      simp [Supplemental.assignmentContext] at site

end Ecma262.Runtime.ExpressionCoverage.Assignment
