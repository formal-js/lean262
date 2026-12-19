module

public import Ecma262.Runtime.AssignmentAudit.Meaning

@[expose] public section

namespace Ecma262.Runtime.AssignmentAudit
open Grammar ScriptSyntax LogicalAudit ReferenceRecords

variable {r : Realm} {opts : Options} {cfg : Config} {path : List Nat} {tail : Bool}
    {span ts : Stream} {ρ env : Env} {children : List Node} {op rhs : Node}
    {kind : Op} {s : JSString} {x y : Syntax.Expr} {δ : Dispatch}

def namedRight (δ : Dispatch) (r : Realm) (s : JSString) (y : Syntax.Expr) : Effect Value :=
  match y.named r with
  | some make => run δ (make (.inl (.str s)))
  | none => evaluateValue δ r (y.eval r)

/-- A binding name comes from the left identifier's StringValue.
Compound operations always evaluate their RHS normally, even when it
admits NamedEvaluation. Logical operations can skip the RHS entirely. -/
def identifierEffects (δ : Dispatch) (r : Realm) (strict : Bool) (s : JSString)
    (y : Syntax.Expr) (kind : Op) : Effect Value :=
  let read : Evaluation := do return .ref (← resolveBinding s strict)
  match kind with
  | .plain => followed (run δ read) fun ref =>
      followed (namedRight δ r s y) fun value =>
        followed (put δ r ref value) fun _ => success value
  | .compound b => OperatorsAudit.compound δ r read false b (y.eval r)
  | .logical l => followed (run δ read) fun ref =>
      followed (ReferenceRecords.get δ r ref) fun (a,post) =>
        if takeRight r a l then
          followed (namedRight δ r s y) fun value =>
            followed (put δ r post value) fun _ => success value
        else success a

theorem identifier_effects (strict : Bool)
    (ok : (Syntax.identifierExpr strict s.val).target = .simple) :
    kind.effects δ r (Syntax.identifierExpr strict s.val) y = identifierEffects δ r strict s y kind := by
  have name : rightValue δ r (Syntax.identifierExpr strict s.val) y = namedRight δ r s y := by
    simp only [Syntax.identifierExpr,dite_eq_left s.property]
    cases h : y.named r <;> simp only [rightValue,namedRight,h] <;> rfl
  cases kind <;> simp only [Op.effects,simple,LogicalAudit.store,ok,name,
    show (Syntax.Target.simple == .webCompat) = false from rfl,Bool.false_eq_true,ite_false]
  all_goals simp only [Syntax.identifierExpr,dite_eq_left s.property]; rfl

theorem identifier
    (valid : validIdentifier cfg.strict cfg.moduleGoal
      (.production .IdentifierReference span ρ children) = true)
    (stored : identifierStringValue (.production .IdentifierReference span ρ children) = some s)
    (allowed : cfg.strict = true → s ≠ lit "eval" ∧ s ≠ lit "arguments")
    (middle : Operator kind op) (rhsKind : rhs.symbol = some .AssignmentExpression)
    (right : compile r opts rhs (2::path) cfg false = .ok (.expr y)) :
    CompilesTo r opts cfg path tail (tree ts env (identifierTree span ρ children) op rhs)
      (fun δ => identifierEffects δ r cfg.strict s y kind) := by
  obtain ⟨static,ok⟩ := identifier_target cfg.strict (r.browser || opts.legacyCallTargets) stored allowed
  have simple : kind.allowed .simple = true := by cases kind <;> rfl
  have left := compile_identifier (opts := opts) (r := r) (path := 0::path) valid stored
  simp only [← identifier_effects cfg.strict ok]
  exact corresponds ⟨rfl,middle,rhsKind⟩ (by cases kind <;> first | trivial | rfl)
    left right (by unfold target; rw [static]; exact simple) (by rw [ok]; exact simple)

/-- A missing required StringValue precludes even reaching GetValue,
NamedEvaluation or PutValue, across all sixteen assignment operators. -/
theorem oversized_target {units : Units} (big : 2^53 ≤ units.length)
    (strict : Bool) :
    run δ (kind.program r (Syntax.identifierExpr strict units) y) = unavailable := by
  rw [program]
  cases kind <;> simp only [Op.effects,simple,LogicalAudit.store,OperatorsAudit.compound,
    Syntax.identifierExpr,dite_eq_right (Nat.not_lt_of_ge big),IR.Expr.eval,IR.Code.denote,run_missing]
  all_goals funext h final out; simp [followed,unavailable]

/-- Parentheses keep the binding reference but disable left-side name
inference for both plain and logical assignment. -/
theorem grouped_name (simple : x.target = .simple) (l : Logical) :
    run δ (Op.plain.program r (grouped x) y) =
      followed (run δ (x.eval r)) (fun ref =>
        followed (evaluateValue δ r (y.eval r)) fun v =>
          followed (put δ r ref v) fun _ => success v) ∧
    run δ ((Op.logical l).program r (grouped x) y) =
      followed (run δ (x.eval r)) (fun ref =>
        followed (ReferenceRecords.get δ r ref) fun (a,post) =>
          if takeRight r a l then
            followed (evaluateValue δ r (y.eval r)) fun v =>
              followed (put δ r post v) fun _ => success v
          else success a) := by
  simp only [program,Op.effects,AssignmentAudit.simple,LogicalAudit.store,
    no_inference (x := grouped x) rfl]
  simp [grouped,simple,IR.Expr.eval]

end Ecma262.Runtime.AssignmentAudit
