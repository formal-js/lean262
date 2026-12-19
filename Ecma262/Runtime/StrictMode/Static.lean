module

public import Ecma262.Runtime.StrictMode.Traversal
public import Ecma262.Runtime.Parameters

@[expose] public section

namespace Ecma262.Runtime.AnnexC
open Grammar Grammar.ExpressionErrors Grammar.SourceCode

variable {cfg : Config} {features : Features} {ts : Stream} {ρ : Env}
  {children : List Node} {points : List CodePoint}

/-- The decoded spelling is tested, so using a Unicode escape to write
a reserved word or one of the two prohibited binding names cannot help. -/
def restrictedName (spelling : List Nat) : Prop :=
  spelling = [101,118,97,108] ∨ spelling = [97,114,103,117,109,101,110,116,115]

theorem identifier_exclusions {kind : NT}
    (valid : validIdentifier true cfg.moduleGoal (.production kind ts ρ children) = true)
    (decoded : identifierCodePoints (.production kind ts ρ children) = some points) :
    points.map Fin.val ∉ strictReserved ∧
      (kind = .BindingIdentifier → ¬restrictedName (points.map Fin.val)) := by
  unfold validIdentifier at valid
  simp only [decoded] at valid
  constructor
  · intro mem
    simp [mem] at valid
  · rintro rfl (h|h) <;> simp [h] at valid

theorem Checked.identifier {kind : NT}
    (valid : Checked cfg features (.production kind ts ρ children))
    (kindOk : kind = .IdentifierReference ∨ kind = .BindingIdentifier ∨ kind = .LabelIdentifier) :
    validIdentifier true cfg.moduleGoal (.production kind ts ρ children) = true := by
  have ok := valid.primary
  cases h : validIdentifier true cfg.moduleGoal (.production kind ts ρ children)
  · rcases kindOk with rfl|rfl|rfl <;> simp only [checkPrimary,h] at ok <;> contradiction
  · rfl

theorem Checked.label_string
    (valid : Checked cfg features (.production .LabelIdentifier ts ρ children)) :
    ∃ s, identifierStringValue (.production .LabelIdentifier ts ρ children) = some s := by
  have ok := valid.primary
  have allowed := valid.identifier (.inr (.inr rfl))
  cases decoded : identifierStringValue (.production .LabelIdentifier ts ρ children) with
  | some s => exact ⟨s,rfl⟩
  | none =>
    simp only [checkPrimary,allowed,decoded] at ok
    contradiction

/-- Includes catch patterns and nested destructuring. A binding is checked
at its own occurrence, independent of the syntax surrounding it. -/
theorem binding_exclusions
    (valid : Checked cfg features (.production .BindingIdentifier ts ρ children))
    (decoded : identifierCodePoints (.production .BindingIdentifier ts ρ children) = some points) :
    points.map Fin.val ∉ strictReserved ∧ ¬restrictedName (points.map Fin.val) := by
  have h := identifier_exclusions (cfg := cfg) (valid.identifier (.inr (.inl rfl))) decoded
  exact ⟨h.1,h.2 rfl⟩

theorem numeric_exclusions {t : Token}
    (valid : Checked cfg features (.token .NumericLiteral t children)) :
    let node := Node.token .NumericLiteral t children
    node.contains .LegacyOctalIntegerLiteral = false ∧
      node.contains .NonOctalDecimalIntegerLiteral = false := by
  have ok := valid.primary
  change (if validNumeric true (.token .NumericLiteral t children) then pure ()
    else throw .syntaxError : ModuleResult Unit) = .ok () at ok
  split at ok
  · rename_i h
    simpa [validNumeric] using h
  · contradiction

theorem string_exclusions {t : Token}
    (valid : Checked cfg features (.token .StringLiteral t children)) :
    let node := Node.token .StringLiteral t children
    node.contains .LegacyOctalEscapeSequence = false ∧
      node.contains .NonOctalDecimalEscapeSequence = false := by
  have ok := valid.primary
  change (if validString true (.token .StringLiteral t children) then pure ()
    else throw .syntaxError : ModuleResult Unit) = .ok () at ok
  split at ok
  · rename_i h
    simpa [validString] using h
  · contradiction

theorem no_with (valid : Checked cfg features (.production .WithStatement ts ρ children)) :
    False := by
  have bad := valid.statement
  simp [validStatementNode,Node.symbol] at bad

theorem restricted_target {ident : Node}
    (decoded : identifierCodePoints (.production .IdentifierReference ts ρ [ident]) = some points)
    (form : ident.symbol = some .Identifier)
    (restricted : restrictedName (points.map Fin.val)) (web : Bool) :
    assignmentTargetType true web (.production .IdentifierReference ts ρ [ident]) = .invalid := by
  change identifierTarget true _ = _
  unfold identifierTarget
  cases ident <;> try contradiction
  all_goals rcases restricted with h|h <;> simp [decoded,h] <;> rfl

theorem no_strict_delete {op x : Node} (delete : Supplemental.terminal op [100,101,108,101,116,101])
    (valid : Checked cfg features (.production .UnaryExpression ts ρ [op,x])) :
    (shape true false x).restrictedDelete = false := by
  have ok := valid.expression
  simpa [validExpressionNode,delete,validDeleteOperand] using ok

theorem no_invalid_assignment {lhs op rhs : Node}
    (valid : Checked cfg features (.production .AssignmentExpression ts ρ [lhs,op,rhs]))
    (ordinary : lhs.symbol ≠ some .AssignmentPattern) (normal : isDestructuring lhs = false) :
    assignmentTargetType true features.callTargets lhs ≠ .invalid := by
  have ok := valid.expression
  intro invalid
  simp [validExpressionNode,validAssignment,normal,ordinary,invalid] at ok

theorem strict_unique (params : List Parameter) (unique comma : Bool) :
    validParameterNames true unique params comma = true ↔ (parameterNames params).Nodup := by
  simp [validParameterNames,requiresUniqueParameterNames]

theorem strict_parameter_names {strict unique : Bool} {params body : Node}
    (mode : (strict || hasUseStrictDirective body) = true)
    (ok : checkParameters strict unique params body = .ok ()) :
    ∃ names, boundNames params = .ok names ∧ names.Nodup := by
  unfold checkParameters at ok
  simp only [GeneratorDefinition.requiresUniqueParameters,mode,Bool.true_or,Bool.or_true,ite_true] at ok
  cases h : boundNames params with
  | error e => rw [h] at ok; split at ok <;> contradiction
  | ok ns =>
    refine ⟨ns,rfl,?_⟩
    rw [h] at ok
    by_cases dup : ns.Nodup
    · exact dup
    · simp [dup,bind,Except.bind] at ok; split at ok <;> contradiction

theorem prefix_target {op : Stream} {operand : Node}
    (valid : Checked cfg features (.production .UpdateExpression ts ρ [.terminal op,operand])) :
    assignmentTargetType true features.callTargets operand ≠ .invalid := by
  simpa [validExpressionNode] using valid.expression

theorem postfix_target {op : Stream} {args : Env} {span : Stream}
    (valid : Checked cfg features (.production .UpdateExpression ts ρ
      [.production .LeftHandSideExpression span args children,.terminal op])) :
    assignmentTargetType true features.callTargets
      (.production .LeftHandSideExpression span args children) ≠ .invalid := by
  simpa [validExpressionNode] using valid.expression

theorem generator_unique {g : GeneratorDefinition} {strict : Bool} {ns : List JSString}
    (mode : (strict || hasUseStrictDirective g.body) = true)
    (valid : g.valid strict = .ok true)
    (names : boundNames g.params = .ok ns) : ns.Nodup := by
  by_cases ok : ns.Nodup
  · exact ok
  unfold GeneratorDefinition.valid at valid
  simp only [mode,GeneratorDefinition.requiresUniqueParameters,Bool.true_or,ite_true,names] at valid
  split at valid
  · exact nomatch valid
  split at valid
  · rename_i binding h
    cases nb : boundNames binding with
    | error e => rw [nb] at valid; exact nomatch valid
    | ok names =>
      rw [nb] at valid
      cases names with
      | nil => exact nomatch valid
      | cons x xs =>
        cases xs with
        | cons => exact nomatch valid
        | nil =>
          by_cases restricted : (x.val == [101,118,97,108] ||
            x.val == [97,114,103,117,109,101,110,116,115]) = true
          · simp only [bind,Except.bind,restricted,ite_true] at valid; exact nomatch valid
          · simp [bind,Except.bind,restricted,ok] at valid; exact nomatch valid
  · simp [bind,Except.bind,ok] at valid; exact nomatch valid

end Ecma262.Runtime.AnnexC
