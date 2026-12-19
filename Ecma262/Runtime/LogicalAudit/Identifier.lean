module

public import Ecma262.Runtime.LogicalAudit.Names
public import Ecma262.Grammar.IdentifierNames.Equality

@[expose] public section

namespace Ecma262.Runtime.LogicalAudit
open Grammar ScriptSyntax
variable {r : Realm} {cfg : Config} {opts : Options} {y : Syntax.Expr}
  {path : List Nat} {span : Stream} {ρ : Env} {children : List Node} {s : JSString}
  {make : (Key ⊕ PrivateName) → Program Value}

def identifierTree (span : Stream) (ρ : Env) (children : List Node) : Node :=
  .production .LeftHandSideExpression span ρ [.production .NewExpression span ρ
    [.production .MemberExpression span ρ [.production .PrimaryExpression span ρ
      [.production .IdentifierReference span ρ children]]]]

theorem compile_identifier
    (valid : validIdentifier cfg.strict cfg.moduleGoal
      (.production .IdentifierReference span ρ children) = true)
    (stored : identifierStringValue (.production .IdentifierReference span ρ children) = some s) :
    compile r opts (identifierTree span ρ children) path cfg false =
      .ok (.expr (Syntax.identifierExpr cfg.strict s.val)) := by
  cases decoded : identifierCodePoints (.production .IdentifierReference span ρ children) with
  | none => simp [identifierStringValue,decoded] at stored
  | some points =>
    have encoded := (IdentifierNames.string_iff decoded).mp stored
    have id : Syntax.identifier cfg (.production .IdentifierReference span ρ children) =
        .ok (.expression (Syntax.identifierExpr cfg.strict s.val)) := by
      simp only [Syntax.identifier,valid,decoded,encoded]
      rfl
    unfold identifierTree
    apply compile_chain (by decide)
    apply compile_chain (by decide)
    apply compile_chain (by decide)
    apply compile_chain (by decide)
    conv =>
      lhs; whnf; arg 2
      change Syntax.identifier cfg (.production .IdentifierReference span ρ children)
      rw [id]
    rfl

theorem identifier_shape (span : Stream) (ρ : Env) (children : List Node) (strict web : Bool) :
    isIdentifierRef (identifierTree span ρ children) = true ∧
    assignmentTargetType strict web (identifierTree span ρ children) =
      ExpressionErrors.identifierTarget strict (.production .IdentifierReference span ρ children) :=
  ⟨rfl,rfl⟩


theorem identifier_target (strict web : Bool)
    (stored : identifierStringValue (.production .IdentifierReference span ρ children) = some s)
    (allowed : strict = true → s ≠ lit "eval" ∧ s ≠ lit "arguments") :
    assignmentTargetType strict web (identifierTree span ρ children) = .simple ∧
    (Syntax.identifierExpr strict s.val).target = .simple := by
  rw [(identifier_shape _ _ _ _ _).2]
  simp only [Syntax.identifierExpr,dite_eq_left s.property]
  cases strict with
  | false => exact ⟨ExpressionErrors.identifierTarget_sloppy _,by simp [Syntax.identifierTarget]⟩
  | true =>
    cases decoded : identifierCodePoints (.production .IdentifierReference span ρ children) with
    | none => simp [identifierStringValue,decoded] at stored
    | some ps =>
      have encoded := (IdentifierNames.string_iff decoded).mp stored
      obtain ⟨noEval,noArgs⟩ := allowed rfl
      have ne : ps.map Fin.val ≠ [101,118,97,108] := by
        intro eq
        have same : ps = [101,118,97,108] :=
          (List.map_inj_right (f := Fin.val) (fun _ _ h => Fin.ext h)).mp eq
        exact noEval (Subtype.ext (by rw [encoded,same]; rfl))
      have na : ps.map Fin.val ≠ [97,114,103,117,109,101,110,116,115] := by
        intro eq
        have same : ps = [97,114,103,117,109,101,110,116,115] :=
          (List.map_inj_right (f := Fin.val) (fun _ _ h => Fin.ext h)).mp eq
        exact noArgs (Subtype.ext (by rw [encoded,same]; rfl))
      constructor
      · simp [ExpressionErrors.identifierTarget,decoded,ne,na]
        split <;> rfl
      · change Syntax.identifierTarget true s = .simple
        simp [Syntax.identifierTarget]
        exact ⟨fun h => noArgs (Subtype.ext h),fun h => noEval (Subtype.ext h)⟩

/-- For a complete identifier target the guard, compiled target,
reference resolution and inferred name all follow from the lexical
checks and StringValue. No premise about the compiled metadata is needed. -/
theorem named_assignment {ts token : Stream} {env : Env} {rhs : Node} (op : Logical)
    (tail : Bool)
    (valid : validIdentifier cfg.strict cfg.moduleGoal
      (.production .IdentifierReference span ρ children) = true)
    (stored : identifierStringValue (.production .IdentifierReference span ρ children) = some s)
    (allowed : cfg.strict = true → s ≠ lit "eval" ∧ s ≠ lit "arguments")
    (word : spelling token = (Binary.store op).text)
    (right : compile r opts rhs (2::path) cfg false = .ok (.expr y))
    (anon : y.named r = some make) :
    let left := identifierTree span ρ children
    isIdentifierRef left = true ∧
    compile r opts (.production .AssignmentExpression ts env [left,.terminal token,rhs])
      path cfg tail = .ok (.expr (valueExpr (.logicalAssign (.identifier s cfg.strict) (some s) op y.code))) ∧
    (y.rhs r).evaluate r (some s) = make (.inl (.str s)) := by
  obtain ⟨static,compiled⟩ := identifier_target cfg.strict (r.browser || opts.legacyCallTargets)
    stored allowed
  refine ⟨(identifier_shape _ _ _ false false).1,?_,?_⟩
  · have validNode := logical_target (ts := ts) (ρ := env) (rhs := rhs)
      (lhs := identifierTree span ρ children) word rfl cfg.strict cfg.moduleGoal
      (r.browser || opts.legacyCallTargets)
    rw [static] at validNode
    have result := compile_binary (tail := tail) word validNode
      (compile_identifier (opts := opts) (r := r) (path := 0::path) valid stored) right
    have permitted : (Binary.store op).allowed (Syntax.identifierExpr cfg.strict s.val) = true :=
      beq_iff_eq.mpr compiled
    rw [permitted] at result
    simp only [Syntax.identifierExpr,dite_eq_left s.property] at result
    exact result
  · rw [IR.Expr.rhs_eq,anon]
    rfl

end Ecma262.Runtime.LogicalAudit
