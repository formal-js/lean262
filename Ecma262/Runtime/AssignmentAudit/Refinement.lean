module

public import Ecma262.Runtime.AssignmentAudit.Compiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.AssignmentAudit
open Grammar Grammar.ASI
set_option maxRecDepth 4096

variable {c : Config} {lhs op rhs a b out : Node} {kind : Op} {ts : Stream} {ρ : Env}

private theorem fixedAux {xs : List Node} {token : Stream}
    (step : Refines c (.production .AssignmentOperator ts ρ xs) out)
    (kids : xs = [.terminal token]) : out = .production .AssignmentOperator ts ρ xs := by
  cases step with
  | unchanged => rfl
  | production sub =>
    subst xs
    cases sub with
    | cons h t => cases h; cases t; rfl
  | assignment _ _ site => simp [Supplemental.assignmentContext] at site

theorem Operator.fixed (shape : Operator kind op) (step : Refines c op out) : out = op := by
  cases shape with
  | plain | logical => cases step; rfl
  | compound => exact fixedAux step rfl

theorem Operator.restored (shape : Operator kind op) (mask : List Bool) :
    Operator kind (restoreSpans mask op) := by
  cases shape with
  | plain w => exact .plain w
  | logical l w => exact .logical l w
  | @compound tok span env x w =>
    change Operator _ (.production .AssignmentOperator (written mask span) env [.terminal tok])
    exact .compound x w

private theorem plain_of_site (shape : Operator kind op)
    (site : Supplemental.terminal op [61] = true) :
    kind = .plain ∧ ∃ token, op = .terminal token ∧ spelling token = [61] := by
  cases shape with
  | plain w => exact ⟨rfl,_,rfl,w⟩
  | compound => contradiction
  | logical l w =>
    change (spelling _ == [61]) = true at site
    rw [Node.span,w] at site
    cases l <;> contradiction

theorem Form.direct (shape : Form lhs op rhs kind)
    (ready : fullyRefined (tree ts ρ lhs op rhs) = true) : Direct lhs kind := by
  have noRequest := ((Supplemental.complete_iff _).mp ready).1
  obtain ⟨l,m,r⟩ := shape
  cases m with
  | compound | logical => trivial
  | @plain token w =>
    change isDestructuring lhs = false
    simpa [tree,Supplemental.request,Supplemental.assignmentRequest,Supplemental.assignmentContext,
      Supplemental.terminal,show (Node.terminal token).symbol = none from rfl,
      Node.text,Node.span,w,l,r] using noRequest

/-- A complete replacement is either pointwise, or exactly a reparse
of the entire left span under AssignmentPattern. In particular neither
compound nor logical assignment accepts a pattern in place of the LHS. -/
inductive Replacement (c : Config) (ρ : Env) (lhs op rhs : Node) (kind : Op) (a b : Node) : Prop
  | direct (left : FullyRefines c lhs a) (right : FullyRefines c rhs b)
      (ordinary : Direct a kind) : Replacement c ρ lhs op rhs kind a b
  | pattern (plain : kind = .plain) (literal : isDestructuring lhs = true)
      (parsed : Parse c .AssignmentPattern (arrowArgs ρ) lhs.span)
      (left : FullyRefines c (root parsed) a) (right : FullyRefines c rhs b) :
      Replacement c ρ lhs op rhs kind a b

private theorem pointwise (shape : Form lhs op rhs kind)
    (left : Refines c lhs a) (right : Refines c rhs b)
    (ready : fullyRefined (tree ts ρ a op b) = true) :
    Replacement c ρ lhs op rhs kind a b := by
  have kids := ((Supplemental.complete_iff _).mp ready).2
  have changed : Form a op b kind :=
    ⟨left.symbol.symm.trans shape.left,shape.middle,right.symbol.symm.trans shape.right⟩
  exact .direct ⟨left,kids a (by simp [tree,Node.children])⟩
    ⟨right,kids b (by simp [tree,Node.children])⟩ (changed.direct ready)

private theorem refineAux {xs : List Node}
    (shape : Form lhs op rhs kind)
    (h : Refines c (.production .AssignmentExpression ts ρ xs) out)
    (ready : fullyRefined out = true) (eq : xs = [lhs,op,rhs]) :
    ∃ a b, out = tree ts ρ a op b ∧ Replacement c ρ lhs op rhs kind a b := by
  cases h with
  | unchanged => subst xs; exact ⟨_,_,rfl,pointwise shape .unchanged .unchanged ready⟩
  | production kids =>
    subst xs
    cases kids with
    | cons l t =>
      cases t with
      | cons m t =>
        cases t with
        | cons r t =>
          cases t
          cases shape.middle.fixed m
          exact ⟨_,_,rfl,pointwise shape l r ready⟩
  | @assignment _ before after _ _ _ _ cover _ site parsed sub rest =>
    cases before with
    | cons => simp [Supplemental.assignmentContext] at site
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      simp only [Supplemental.assignmentContext,Bool.and_eq_true] at site
      have plain := (plain_of_site shape.middle site.2.1).1
      cases rest with
      | cons m t =>
        cases t with
        | cons r t =>
          cases t
          cases shape.middle.fixed m
          have kids := ((Supplemental.complete_iff _).mp ready).2
          exact ⟨_,_,rfl,.pattern plain site.1.2 parsed
            ⟨sub,kids _ (by simp [Node.children])⟩ ⟨r,kids _ (by simp [Node.children])⟩⟩

theorem Form.refined (shape : Form lhs op rhs kind)
    (step : FullyRefines c (tree ts ρ lhs op rhs) out) :
    ∃ a b, out = tree ts ρ a op b ∧ Replacement c ρ lhs op rhs kind a b :=
  refineAux shape step.refines step.complete rfl

private theorem ordinary_ready (shape : Form lhs op rhs kind) (direct : Direct lhs kind) :
    Supplemental.request (tree ts ρ lhs op rhs) = none := by
  obtain ⟨l,m,r⟩ := shape
  cases m with
  | plain =>
    change isDestructuring lhs = false at direct
    simp [tree,Supplemental.request,Supplemental.assignmentRequest,Supplemental.assignmentContext,direct]
  | compound => simp [tree,Supplemental.request,Supplemental.assignmentRequest,
      Supplemental.assignmentContext,Supplemental.terminal,Node.symbol]
  | @logical token k w =>
    cases k <;> simp [tree,Supplemental.request,Supplemental.assignmentRequest,
      Supplemental.assignmentContext,Supplemental.terminal,Node.symbol,Node.text,Node.span,w,
      Op.word,LogicalAudit.Binary.text,LogicalAudit.symbol]

theorem Form.refined_iff (shape : Form lhs op rhs kind) :
    FullyRefines c (tree ts ρ lhs op rhs) out ↔
      ∃ a b, out = tree ts ρ a op b ∧ Replacement c ρ lhs op rhs kind a b := by
  refine ⟨shape.refined,?_⟩
  rintro ⟨a,b,rfl,branch⟩
  cases branch with
  | direct l r plain =>
    have updated : Form a op b kind :=
      ⟨l.refines.symbol.symm.trans shape.left,shape.middle,r.refines.symbol.symm.trans shape.right⟩
    refine ⟨.production (.cons l.refines (.cons .unchanged (.cons r.refines .nil))),?_⟩
    rw [Supplemental.complete_iff]
    refine ⟨ordinary_ready updated plain,?_⟩
    simp only [tree,Node.children,List.forall_mem_cons,List.not_mem_nil]
    exact ⟨l.complete,by cases shape.middle <;> rfl,r.complete,fun _ h => h.elim⟩
  | pattern plain literal parsed l r =>
    subst kind
    obtain ⟨left,middle,right⟩ := shape
    cases middle with
    | plain w => exact (DestructuringAudit.refined_assignment left literal w right parsed l r).1

def middleMask (mask : List Bool) (a : Node) := mask.drop a.span.length

def rightMask (mask : List Bool) (a op : Node) := (middleMask mask a).drop op.span.length

theorem restore_tree (mask : List Bool) (ts : Stream) (ρ : Env) (a op b : Node) :
    restoreSpans mask (tree ts ρ a op b) =
      tree (written mask ts) ρ (restoreSpans mask a)
        (restoreSpans (middleMask mask a) op) (restoreSpans (rightMask mask a op) b) := rfl

theorem restored_symbol (mask : List Bool) (x : Node) :
    (restoreSpans mask x).symbol = x.symbol := ASI.restoreSpans_symbol mask x

theorem Form.restored (shape : Form lhs op rhs kind)
    (mask : List Bool) :
    Form (restoreSpans mask lhs) (restoreSpans (middleMask mask lhs) op)
      (restoreSpans (rightMask mask lhs op) rhs) kind :=
  ⟨(restored_symbol ..).trans shape.left,shape.middle.restored _,
    (restored_symbol ..).trans shape.right⟩

end Ecma262.Runtime.AssignmentAudit
