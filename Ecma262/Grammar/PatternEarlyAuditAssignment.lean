module

public import Ecma262.Grammar.PatternEarlyAuditTargets

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.PatternEarlyAudit
open Supplemental
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

variable {c : Config} {x y lhs out : Node} {ts : Stream} {ρ : Env}
    {strict md web : Bool}

def target (ts : Stream) (ρ : Env) (v : Node) :=
  Node.production .DestructuringAssignmentTarget ts ρ [v]

def Replacement (c : Config) (ρ : Env) (lhs x : Node) : Prop :=
  ∃ p : Parse c .AssignmentPattern (arrowArgs ρ) lhs.span, FullyRefines c (root p) x

theorem Replacement.kind (p : Replacement c ρ lhs x) : x.symbol = some .AssignmentPattern := by
  obtain ⟨_,ref,_⟩ := p
  exact ref.symbol.symm.trans (parsed _)

theorem Replacement.span (p : Replacement c ρ lhs x) : x.span = lhs.span := by
  obtain ⟨_,ref,_⟩ := p
  exact ref.span.symm.trans (root_span _)

theorem preserved (tag : lhs.symbol = some .LeftHandSideExpression) (step : Refines c lhs x) :
    isDestructuring x = bare lhs := by
  rw [raw_target (step.symbol.symm.trans tag),bare_stable step]

theorem target_ready :
    fullyRefined (target ts ρ x) = true ↔
    (x.symbol = some .LeftHandSideExpression → isDestructuring x = false) ∧
      fullyRefined x = true := by
  rw [complete_iff]
  simp [target,request,assignmentRequest,assignmentContext,Node.children]

def TargetChoice (c : Config) (ρ : Env) (lhs x : Node) : Prop :=
  (bare lhs = true ∧ Replacement c ρ lhs x) ∨
  (bare lhs = false ∧ FullyRefines c lhs x)

private theorem original (tag : lhs.symbol = some .LeftHandSideExpression)
    (step : Refines c lhs x) (done : fullyRefined (target ts ρ x) = true) :
    TargetChoice c ρ lhs x := by
  obtain ⟨off,done⟩ := target_ready.mp done
  exact .inr ⟨(preserved tag step).symm.trans (off (step.symbol.symm.trans tag)),step,done⟩

/-- Keeping a literal in the target position can never avoid the
supplemental parse, even by refining descendants of that literal. -/
theorem target_iff (tag : lhs.symbol = some .LeftHandSideExpression) :
    FullyRefines c (target ts ρ lhs) out ↔ ∃ x, out = target ts ρ x ∧ TargetChoice c ρ lhs x := by
  constructor
  · rintro ⟨step,done⟩
    unfold target at step
    generalize eq : [lhs] = cs at step
    cases step with
    | unchanged =>
      subst cs
      exact ⟨_,rfl,original tag .unchanged done⟩
    | production below =>
      subst cs
      cases below with | cons h t =>
        cases t
        exact ⟨_,rfl,original tag h done⟩
    | assignment cover sym used parse sub rest =>
      unfold assignmentContext at used
      split at used <;> try contradiction
      · cases eq
        cases rest
        have bareL : bare lhs = true := by simpa [←raw_target tag,tag] using used
        exact ⟨_,rfl,.inl ⟨bareL,parse,sub,(target_ready.mp done).2⟩⟩
      · simp at used
  · rintro ⟨x,rfl,h⟩
    rcases h with ⟨bareL,parse,sub,done⟩|⟨off,step,done⟩
    · refine ⟨.assignment (nt := .DestructuringAssignmentTarget) (before := []) (after := [])
        lhs tag ?_ parse sub .nil,target_ready.mpr ⟨?_,done⟩⟩
      · simp [assignmentContext,tag,raw_target tag,bareL]
      · simp [←sub.symbol,parsed]
    · exact ⟨.production (.cons step .nil),
        target_ready.mpr ⟨fun _ => (preserved tag step).trans off,done⟩⟩

inductive Rest where
  | property
  | element
  deriving DecidableEq

def Rest.nt : Rest → NT
  | .property => .AssignmentRestProperty
  | .element => .AssignmentRestElement

def clause (k : Rest) (span : Stream) (env : Env) (dots : Stream) (v : Node) :=
  Node.production k.nt span env [.terminal dots,v]

variable {k : Rest} {span dots : Stream} {env : Env}

theorem clause_ready :
    fullyRefined (clause k span env dots x) = true ↔ fullyRefined x = true := by
  rw [complete_iff]
  cases k <;> simp [request,clause,Rest.nt,Node.children,show fullyRefined (.terminal dots) = true by rfl]

theorem subclause (p : FullyRefines c (clause k span env dots x) out) :
    ∃ y, out = clause k span env dots y ∧ FullyRefines c x y := by
  obtain ⟨step,done⟩ := p
  unfold clause at step
  generalize eq : [.terminal dots,x] = cs at step
  cases k <;> simp only [Rest.nt] at step <;> cases step
  all_goals first
    | subst cs; exact ⟨_,rfl,.unchanged,((complete_iff _).mp done).2 _ (.tail _ (.head _))⟩
    | subst cs
      rename_i tail
      cases tail with | cons h t =>
        cases h
        cases t with | cons sub u =>
          cases u
          exact ⟨_,rfl,sub,((complete_iff _).mp done).2 _ (.tail _ (.head _))⟩
    | simp [assignmentContext] at *

/-- Exactly the two local early-error predicates at the rest node and
at its immediate target. The other obligations on the selected target
subtree are independently traversed by the full expression checker. -/
def RestOK (strict md web : Bool) (n : Node) : Prop :=
  validExpressionNode strict md web n = true ∧
  ∀ child ∈ n.children, validExpressionNode strict md web child = true

theorem rest_ok :
    RestOK strict md web (clause k span env dots (target ts ρ x)) ↔
      (ExpressionErrors.pattern x = true ∧ k = .element) ∨
      (ExpressionErrors.pattern x = false ∧ assignmentTargetType strict web x = .simple) := by
  cases k <;> cases flag : ExpressionErrors.pattern x <;>
    simp [RestOK,clause,Rest.nt,target,Node.children,validExpressionNode,flag,validLeftHandSide]

theorem rest_iff (tag : lhs.symbol = some .LeftHandSideExpression) :
    (FullyRefines c (clause k span env dots (target ts ρ lhs)) out ∧ RestOK strict md web out) ↔
      ∃ x, out = clause k span env dots (target ts ρ x) ∧
        ((bare lhs = true ∧ k = .element ∧ Replacement c ρ lhs x) ∨
          (bare lhs = false ∧ FullyRefines c lhs x ∧ assignmentTargetType strict web x = .simple)) := by
  have ordinary {x : Node} (no : bare lhs = false) (step : FullyRefines c lhs x) :
      ExpressionErrors.pattern x = false := by
    simp only [ExpressionErrors.pattern,← step.refines.symbol,tag,preserved tag step.refines,no]; rfl
  have nested {x : Node} (sel : Replacement c ρ lhs x) : ExpressionErrors.pattern x = true := by
    simp [ExpressionErrors.pattern,sel.kind]
  constructor
  · rintro ⟨p,ok⟩
    obtain ⟨y,rfl,t⟩ := subclause p
    obtain ⟨x,rfl,h⟩ := (target_iff tag).mp t
    rw [rest_ok] at ok
    refine ⟨_,rfl,?_⟩
    rcases h with ⟨yes,sel⟩|⟨no,step⟩
    · simp only [nested sel, reduceCtorEq, true_and, false_and, or_false] at ok
      exact .inl ⟨yes,ok,sel⟩
    · simp only [ordinary no step, reduceCtorEq, true_and, false_and, false_or] at ok
      exact .inr ⟨no,step,ok⟩
  · rintro ⟨x,rfl,h⟩
    have choice : TargetChoice c ρ lhs x :=
      h.imp (fun a => ⟨a.1,a.2.2⟩) (fun a => ⟨a.1,a.2.1⟩)
    have sub := (target_iff (ts := ts) tag).mpr ⟨_,rfl,choice⟩
    refine ⟨⟨.production (.cons .unchanged (.cons sub.refines .nil)),clause_ready.mpr sub.complete⟩,
      rest_ok.mpr ?_⟩
    exact h.imp (fun a => ⟨nested a.2.2,a.2.1⟩) (fun a => ⟨ordinary a.1 a.2.1,a.2.2⟩)

end Ecma262.Grammar.PatternEarlyAudit
