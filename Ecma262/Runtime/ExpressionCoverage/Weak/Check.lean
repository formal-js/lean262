module

public import Ecma262.Grammar.SourceCode
public import Ecma262.Runtime.ExpressionCoverage.Weak.Identifier

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Weak
open Grammar Grammar.SourceCode

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

variable {cfg : Config} {x params body : Node} {s unique : Bool}

/-- The local directive still restricts the parameter grammar in
non-strict code. Relaxing outer strictness can only discard a uniqueness
check on a list already known to have distinct names. -/
theorem parameters (h : checkParameters true unique params body = .ok ()) :
    checkParameters s unique params body = .ok () := by
  simp only [checkParameters] at h ⊢
  split at h
  · contradiction
  rename_i no
  rw [ite_eq_right no]
  cases names : boundNames params with
  | error => rw [names] at h; contradiction
  | ok xs =>
    rw [names] at h
    simp only [GeneratorDefinition.requiresUniqueParameters,Bool.true_or,Bool.or_true,
      ite_true,bind,Except.bind] at h ⊢
    by_cases nd : xs.Nodup
    · simp only [nd,ite_true,ite_self] at h ⊢
      exact h
    · rw [ite_eq_right nd] at h
      contradiction

theorem definition {g : GeneratorDefinition} (h : g.valid true = .ok true) :
    g.valid s = .ok true := by
  cases s
  case true => exact h
  cases d : hasUseStrictDirective g.body
  case true =>
    simpa only [GeneratorDefinition.valid,d,Bool.or_true] using h
  simp only [GeneratorDefinition.valid,d,Bool.false_and, Bool.false_or,Bool.true_or,ite_true,
    Bool.false_eq_true,ite_false] at h ⊢
  have need : GeneratorDefinition.requiresUniqueParameters true g.params = true := rfl
  simp only [need,ite_true] at h
  let rest : ModuleResult Bool := do
    let names ← boundNames g.params
    if decide names.Nodup then
      let lexical ← lexicallyDeclaredNames g.body
      if names.any lexical.contains then return false
      return g.validReferences
    else return false
  have passes : rest = .ok true := by
    cases b : g.binding with
    | none => rw [b] at h; exact h
    | some name =>
      rw [b] at h
      cases e : boundNames name with
      | error => simp only [e,bind,Except.bind] at h; contradiction
      | ok ids =>
        simp only [e,bind,Except.bind] at h
        rcases ids with _|⟨id,_|⟨_,_⟩⟩
        · contradiction
        · simp only at h
          split at h
          · cases h
          · exact h
        · contradiction
  simp only [rest,bind,Except.bind] at passes ⊢
  cases names : boundNames g.params with
  | error => rw [names] at passes; contradiction
  | ok xs =>
    rw [names] at passes
    by_cases nd : xs.Nodup
    · simp only [nd,decide_true,ite_true,ite_self] at passes ⊢
      exact passes
    · simp only [nd,decide_false,Bool.false_eq_true,ite_false] at passes
      cases passes

theorem generator (h : validGenerator true x = .ok true) : validGenerator s x = .ok true := by
  unfold validGenerator at h ⊢
  cases found : GeneratorDefinition.ofNode x with
  | error => rw [found] at h; contradiction
  | ok g =>
    rw [found] at h
    simp only [bind,Except.bind] at h ⊢
    cases ok : g.valid true with
    | error => rw [ok] at h; contradiction
    | ok valid =>
      rw [ok] at h
      cases valid
      · cases h
      rw [definition (s := s) ok]
      exact h

/-- Every definition that satisfies the strict checks also satisfies
the checks at the same grammar goal and feature flags under a possibly
weaker enclosing mode. A local directive remains effective. -/
theorem check (h : checkFunction {cfg with strict := true} x = .ok ()) :
    checkFunction cfg x = .ok () := by
  cases gen : GeneratorDefinition.isGenerator x
  case true =>
    simp only [checkFunction,gen,ite_true] at h ⊢
    cases ok : validGenerator true x with
    | error => rw [ok] at h; contradiction
    | ok pass =>
      rw [ok] at h
      cases pass
      · contradiction
      rw [generator (s := cfg.strict) ok]
      exact h
  cases sym : x.symbol
  case none => simp only [checkFunction,gen,sym,Bool.false_eq_true,ite_false]; rfl
  case some k =>
    simp only [checkFunction,gen,sym,Bool.false_eq_true,ite_false,Bool.true_or] at h ⊢
    split at h
    case isFalse e => rw [ite_eq_right e]; exact h
    rename_i relevant
    rw [ite_eq_left relevant]
    split at h
    case isTrue e => rw [ite_eq_left e]; exact h
    rename_i core
    rw [ite_eq_right core]
    cases found : x.children.find? (fun n => n.symbol.any StrictMode.isBody) with
    | none => rw [found] at h; exact h
    | some body =>
      rw [found] at h
      cases binding : StatementErrors.direct x .BindingIdentifier
      case' some name =>
        simp only [binding] at h ⊢
        split at h
        case isFalse => contradiction
        rename_i good
        have valid := identifier (s := hasUseStrictDirective body || cfg.strict)
          (by cases cfg.strict <;> cases hasUseStrictDirective body <;> decide) good
        rw [ite_eq_left valid]
      case' none =>
        simp only [binding] at h ⊢
      all_goals
        cases actual : x.children.find? parameterNode with
        | none => rw [actual] at h; exact h
        | some params =>
          rw [actual] at h
          cases pass : checkParameters true ((k == .ArrowFunction || k == .AsyncArrowFunction) ||
              (k == .MethodDefinition || k == .AsyncMethod)) params body with
          | error => simp only [pass] at h; contradiction
          | ok u =>
            cases u
            simp only [pass] at h
            simp only [parameters (s := cfg.strict) pass]
            exact h

end Ecma262.Runtime.ExpressionCoverage.Weak
