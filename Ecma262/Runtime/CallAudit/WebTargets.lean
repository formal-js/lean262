module

public import Ecma262.Runtime.CallAudit

@[expose] public section

namespace Ecma262.Runtime.CallAudit.WebTargets
open Grammar ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

/-- Both call alternatives with the LeftHandSideExpression wrapper. -/
def lhs (ts : Grammar.Stream) (env : Env) (xs : List Node) : Node :=
  .production .LeftHandSideExpression ts env [.production .CallExpression ts env xs]

inductive CallParts : List Node → Prop
  | raw : CallParts [.production .CoverCallExpressionAndAsyncArrowHead ts env xs]
  | refined : CallParts [.production .CallMemberExpression ts env xs]
  | recursive : CallParts [f,.production .Arguments ts env xs]

variable {xs : List Node} {ts : Grammar.Stream} {env : Env} {strict web : Bool}
  {r : Realm} {c : Config} {legacy : Bool} {δ : Dispatch} {x y : Syntax.Expr}

theorem targetType (parts : CallParts xs) :
    assignmentTargetType strict web (lhs ts env xs) = ExpressionErrors.callTarget strict web := by
  cases parts <;> rfl

/-- A logical assignment token is neither the plain equals sign nor
an AssignmentOperator. The strictness and feature tests operate on
the surrounding code, independent of the callee's strictness. -/
theorem early (parts : CallParts xs) (op : Node) :
    ExpressionErrors.validAssignment strict web (lhs ts env xs) op =
      (web && !strict && (Supplemental.terminal op [61] || op.symbol == some .AssignmentOperator)) := by
  have nod : isDestructuring (lhs ts env xs) = false := rfl
  have kind : (lhs ts env xs).symbol = some .LeftHandSideExpression := rfl
  simp only [ExpressionErrors.validAssignment,nod,kind,targetType parts]
  cases web <;> cases strict <;> cases Supplemental.terminal op [61] <;>
    cases op.symbol == some .AssignmentOperator <;> rfl

theorem updateEarly (parts : CallParts xs) (op : Grammar.Stream) (modGoal : Bool) :
    validExpressionNode strict modGoal web
        (.production .UpdateExpression ts env [lhs ts env xs,.terminal op]) = (web && !strict) ∧
    validExpressionNode strict modGoal web
        (.production .UpdateExpression ts env [.terminal op,lhs ts env xs]) = (web && !strict) := by
  change (assignmentTargetType strict web (lhs ts env xs) != .invalid) = _ ∧
    (assignmentTargetType strict web (lhs ts env xs) != .invalid) = _
  rw [targetType parts]
  cases web <;> cases strict <;> exact ⟨rfl,rfl⟩

def failAfter (p : Evaluation) : Program Value := do
  let _ ← p
  Program.raise .referenceError

def form (r : Realm) (c : Config) (legacy : Bool) (x y : Syntax.Expr) (op : List Nat) :=
  Syntax.production r c legacy .AssignmentExpression [.expression x,.word op,.expression y]

/-- The domain is read directly from the generated AssignmentOperator rules. -/
def ordinary (op : List Nat) :=
  op = [61] ∨ ∃ rule ∈ rulesAssignmentOperator, rule.rhs = [.word op]

theorem write (op : List Nat) (domain : ordinary op) (h : x.target = .webCompat) :
    ∃ code, form r c legacy x y op = .ok (Syntax.result code) ∧
      code.denote r = (do return .value (← failAfter (x.eval r))) := by
  obtain ⟨_,t,_⟩ := x
  change t = .webCompat at h
  subst t
  rcases domain with rfl | ⟨rule,member,same⟩
  · exact ⟨_,rfl,rfl⟩
  simp only [rulesAssignmentOperator,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.cons.injEq,Atom.word.injEq,and_true] at same <;> subst op <;> exact ⟨_,rfl,rfl⟩

theorem disallowed (op : List Nat) (h : x.target = .invalid) :
    Syntax.assignment x op y = .error .syntaxError := by
  obtain ⟨_,t,_⟩ := x
  change t = .invalid at h
  subst t
  rfl

theorem logical (op : List Nat) (domain : op ∈ [[38,38,61],[124,124,61],[63,63,61]])
    (h : x.target = .webCompat) : form r c legacy x y op = .error .syntaxError := by
  obtain ⟨_,t,_⟩ := x
  change t = .webCompat at h
  subst t
  simp only [List.mem_cons,List.not_mem_nil,or_false] at domain
  rcases domain with rfl | rfl | rfl <;> rfl

theorem updates (op : List Nat) (both : op = [43,43] ∨ op = [45,45])
    (h : x.target = .webCompat) :
    (∃ code, Syntax.production r c legacy .UpdateExpression [.expression x,.word op] =
      .ok (Syntax.result code) ∧ code.denote r = (do return .value (← failAfter (x.eval r)))) ∧
    (∃ code, Syntax.production r c legacy .UpdateExpression [.word op,.expression x] =
      .ok (Syntax.result code) ∧ code.denote r = (do return .value (← failAfter (x.eval r)))) := by
  obtain ⟨_,t,_⟩ := x
  change t = .webCompat at h
  subst t
  rcases both with rfl | rfl <;> exact ⟨⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩⟩


/-- Ordinary assignments and updates use ? Evaluation. A successful
call is followed by a ReferenceError in its final heap. Any abrupt
completion propagates instead. No part of the right-hand side runs. -/
theorem failAfter_iff (lhs : Evaluation) :
    Runs δ h (failAfter lhs) f out ↔
      (∃ value, Runs δ h lhs f (.ok value) ∧ out = .error (.fault .referenceError)) ∨
      (∃ err, Runs δ h lhs f (.error err) ∧ out = .error err) := by
  change run δ (failAfter lhs) h f out ↔ _
  simp only [failAfter,Bind.bind,run_bind,run_raise]
  simp only [followed,ReferenceRecords.failure,run]
  grind

theorem assigned (enabled : (r.browser || legacy) && !c.strict)
    (items : List IR.Arg) (op : List Nat) (domain : ordinary op) :
    Corresponds δ r (form r c legacy (translated r c legacy false x items) y op) .invalid
      (followed (CallAudit.call δ r c.strict false (x.eval r)
        (argumentListEvaluation r (IR.Arg.denoteAll r items)))
        (fun _ => failure .referenceError)) := by
  have web : (translated r c legacy false x items).target = .webCompat :=
    ite_eq_left enabled
  obtain ⟨code,eq,meaning⟩ := write (r := r) (c := c) (legacy := legacy) (y := y) op domain web
  rw [eq]
  refine ⟨_,rfl,rfl,?_⟩
  change run δ (code.denote r) = _
  rw [meaning,translated_eval]
  simp only [failAfter,Bind.bind,pure,run_bind,run_raise,run_done,
    run_evaluate,valueResult,followed_assoc,followed_success,followed_failure]

end Ecma262.Runtime.CallAudit.WebTargets
