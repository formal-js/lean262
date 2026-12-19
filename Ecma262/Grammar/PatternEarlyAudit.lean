module

public import Ecma262.Grammar.PatternEarlyAuditDeclarations
public import Ecma262.Grammar.PatternEarlyAuditAssignment
public import Ecma262.Grammar.PatternEarlyAuditLayout
public import Ecma262.Grammar.PatternEarlyAuditLoops
public import Ecma262.Grammar.PatternEarlyAuditComma

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.PatternEarlyAudit
open Supplemental

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {c : Config} {x y lhs out : Node} {ts span dots : Stream} {ρ env : Env}
    {strict web md json : Bool} {k : Rest}

private theorem shape_target {args : List Argument} {rest : Stream}
    (d : Derivation c (productions c) ρ [.call .LeftHandSideExpression args] ts rest) :
    ∃ lhs, d.forest = [lhs] ∧ lhs.symbol = some .LeftHandSideExpression := by
  cases d with | call _ _ _ _ next => cases next; exact ⟨_,rfl,rfl⟩

private theorem shape_rest {rest : Stream}
    (d : Derivation c (productions c) ρ [.word [46,46,46],
      .call .DestructuringAssignmentTarget [.pass .Yield,.pass .Await]] ts rest) :
    ∃ tok s lhs, tok.text.map Fin.val = [46,46,46] ∧
      d.forest = [.terminal [tok],target s (bindArgs c ρ [.pass .Yield,.pass .Await]) lhs] ∧
      lhs.symbol = some .LeftHandSideExpression := by
  cases d with | word w more =>
    cases more with | call rule _ sub _ next =>
      cases next
      change _ ∈ rulesDestructuringAssignmentTarget at rule
      simp only [rulesDestructuringAssignmentTarget,List.mem_singleton] at rule
      cases rule
      obtain ⟨lhs,eq,tag⟩ := shape_target sub
      rename_i part _ _
      refine ⟨_,part,lhs,w,?_,tag⟩
      simp only [Derivation.forest,eq,target]

theorem generated (k : Rest) (p : Parse c k.nt args span) :
    let mode := bindArgs c (fun _ => false) args
    ∃ tok s lhs, tok.text.map Fin.val = [46,46,46] ∧
      root p = clause k span mode [tok] (target s (bindArgs c mode [.pass .Yield,.pass .Await]) lhs) ∧
      lhs.symbol = some .LeftHandSideExpression := by
  cases p with | call rule _ sub _ next =>
    cases next
    rw [show productions c k.nt = rulesAssignmentRestProperty by cases k <;> rfl] at rule
    simp only [rulesAssignmentRestProperty,List.mem_singleton] at rule
    cases rule
    obtain ⟨tok,s,lhs,w,shape,tag⟩ := shape_rest sub
    exact ⟨tok,s,lhs,w,congrArg (Node.production _ _ _) shape,tag⟩

private def visit (md web json : Bool) (mode : Bool) (x : Node) : ModuleResult Unit := do
  unless validExpressionNode mode md web x do throw .syntaxError
  ExpressionErrors.checkPrimary mode md json x

private def frame (self : ModuleResult Unit) (kids : List (ModuleResult Unit)) :
    ModuleResult Unit := do
  self
  for kid in kids do kid

private theorem frame_ok (self : ModuleResult Unit) (kids : List (ModuleResult Unit)) :
    frame self kids = .ok () ↔ self = .ok () ∧ ∀ kid ∈ kids, kid = .ok () := by
  induction kids generalizing self with
  | nil => cases self <;> simp [frame,Bind.bind,Except.bind,pure,Except.pure]
  | cons x xs ih =>
    have later := ih (.ok ())
    simp only [true_and] at later
    rw [List.forall_mem_cons,← later]
    cases self <;> cases x <;> simp [frame,List.forIn_cons,Bind.bind,Except.bind,pure,Except.pure]

private theorem walk (p : Bool → Node → ModuleResult Unit)
    (marker : p strict (.terminal dots) = .ok ()) :
    forEachWithMode strict (clause k span env dots (target ts ρ x)) p = .ok () ↔
      p strict (clause k span env dots (target ts ρ x)) = .ok () ∧
      p strict (target ts ρ x) = .ok () ∧ forEachWithMode strict x p = .ok () := by
  have same : forEachWithMode strict (clause k span env dots (target ts ρ x)) p =
      frame (p strict (clause k span env dots (target ts ρ x)))
        [frame (p strict (.terminal dots)) [],frame (p strict (target ts ρ x))
          [forEachWithMode strict x p]] := by
    cases strict <;> cases k <;> cases x <;> rfl
  rw [same]
  simp [frame_ok,marker]

private theorem visit_ok (pr : ExpressionErrors.checkPrimary strict md json x = .ok ()) :
    visit md web json strict x = .ok () ↔ validExpressionNode strict md web x = true := by
  unfold visit
  cases validExpressionNode strict md web x <;> simp [pr,Bind.bind,Except.bind,
    throw,MonadExcept.throw]

private theorem checked (ready : fullyRefined x = true) (off : hasUseStrictDirective x = false) :
    ExpressionErrors.check c web json x =
      forEachWithMode (c.strict || c.moduleGoal) x (visit c.moduleGoal web json) := by
  unfold ExpressionErrors.check
  rw [normalize_complete ready]
  simp only [ready,off,Bool.or_false]
  rfl

theorem descend (ready : fullyRefined (clause k span env dots (target ts ρ x)) = true)
    (tag : x.symbol = some .LeftHandSideExpression ∨ x.symbol = some .AssignmentPattern) :
    ExpressionErrors.check c web json (clause k span env dots (target ts ρ x)) = .ok () ↔
      RestOK (c.strict || c.moduleGoal) c.moduleGoal web (clause k span env dots (target ts ρ x)) ∧
      ExpressionErrors.check c web json x = .ok () := by
  have off : hasUseStrictDirective x = false := by
    cases x <;> simp only [Node.symbol,Option.some.injEq] at tag
    · contradiction
    · rfl
    · rcases tag with rfl|rfl <;> rfl
  have inner := (target_ready.mp (clause_ready.mp ready)).2
  rw [checked ready (by cases k <;> rfl),checked inner off,walk _ (by rfl)]
  rw [visit_ok (by cases k <;> rfl),visit_ok (by rfl)]
  simp only [RestOK,show (clause k span env dots (target ts ρ x)).children =
      [.terminal dots,target ts ρ x] by rfl,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,show validExpressionNode (c.strict || c.moduleGoal) c.moduleGoal web
      (.terminal dots) = true by rfl,true_and,and_true,and_assoc]


private theorem checked_rest (tag : lhs.symbol = some .LeftHandSideExpression) :
    (FullyRefines c (clause k span env dots (target ts ρ lhs)) out ∧
      ExpressionErrors.check c web json out = .ok ()) ↔
    ∃ x, out = clause k span env dots (target ts ρ x) ∧
      ExpressionErrors.check c web json x = .ok () ∧
        ((bare lhs = true ∧ k = .element ∧ Replacement c ρ lhs x) ∨
         (bare lhs = false ∧ FullyRefines c lhs x ∧
            assignmentTargetType (c.strict || c.moduleGoal) web x = .simple)) := by
  constructor
  · rintro ⟨p,ok⟩
    obtain ⟨y,rfl,t⟩ := subclause p
    obtain ⟨x,rfl,h⟩ := (target_iff tag).mp t
    have selected : x.symbol = some .LeftHandSideExpression ∨ x.symbol = some .AssignmentPattern :=
      h.elim (fun a => .inr a.2.kind) (fun a => .inl (a.2.refines.symbol.symm.trans tag))
    obtain ⟨outer,inner⟩ := (descend p.complete selected).mp ok
    obtain ⟨z,eq,choice⟩ := (rest_iff tag).mp ⟨p,outer⟩
    simp only [clause,target,Node.production.injEq,List.cons.injEq,true_and,and_true] at eq
    subst z
    exact ⟨x,rfl,inner,choice⟩
  · rintro ⟨x,rfl,inner,h⟩
    have selected : x.symbol = some .LeftHandSideExpression ∨ x.symbol = some .AssignmentPattern :=
      h.elim (fun a => .inr a.2.2.kind) (fun a => .inl (a.2.1.refines.symbol.symm.trans tag))
    obtain ⟨p,outer⟩ := (rest_iff (md := c.moduleGoal) (span := span) (env := env)
      (dots := dots) (ts := ts) tag).mpr ⟨x,rfl,h⟩
    exact ⟨p,(descend p.complete selected).mpr ⟨outer,inner⟩⟩

/-- From an actual derivation of either assignment rest alternative,
the full refinement and expression checker succeed exactly for a simple
refined target, or (array case only) a bare literal that re-parses as
an assignment pattern. In both cases all expression errors of the
chosen subtree are retained, including any further nested rest checks. -/
theorem generated_rest (k : Rest) (p : Parse c k.nt args span) :
    let mode := bindArgs c (fun _ => false) args
    let flags := bindArgs c mode [.pass .Yield,.pass .Await]
    ∃ tok s lhs, tok.text.map Fin.val = [46,46,46] ∧
      root p = clause k span mode [tok] (target s flags lhs) ∧
      lhs.symbol = some .LeftHandSideExpression ∧
      ∀ out web json, (FullyRefines c (root p) out ∧
        ExpressionErrors.check c web json out = .ok ()) ↔
      ∃ x, out = clause k span mode [tok] (target s flags x) ∧
        ExpressionErrors.check c web json x = .ok () ∧
          ((bare lhs = true ∧ k = .element ∧ Replacement c flags lhs x) ∨
           (bare lhs = false ∧ FullyRefines c lhs x ∧
             assignmentTargetType (c.strict || c.moduleGoal) web x = .simple)) := by
  obtain ⟨tok,s,lhs,dots,shape,tag⟩ := generated k p
  refine ⟨tok,s,lhs,dots,shape,tag,?_⟩
  intro out web json
  rw [shape]
  exact checked_rest tag

end Ecma262.Grammar.PatternEarlyAudit
