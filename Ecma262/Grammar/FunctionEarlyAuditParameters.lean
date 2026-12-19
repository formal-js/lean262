module

public import Ecma262.Grammar.SourceCode

@[expose] public section

namespace Ecma262.Grammar.FunctionEarlyAudit
open SourceCode
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

/-- The non-simple ban in the FormalParameters early error applies
specifically to the alternative FormalParameters : FormalParameterList. -/
def NonSimpleList (params : Node) : Prop :=
  ∃ ts ρ us σ xs,
    params = .production .FormalParameters ts ρ [.production .FormalParameterList us σ xs] ∧
    GeneratorDefinition.simple (.production .FormalParameterList us σ xs) = false

theorem requires_iff (strict : Bool) (params : Node) :
    GeneratorDefinition.requiresUniqueParameters strict params = true ↔
      strict = true ∨ params.symbol = some .UniqueFormalParameters ∨ NonSimpleList params := by
  unfold GeneratorDefinition.requiresUniqueParameters
  simp only [Bool.or_eq_true,beq_iff_eq,or_assoc]
  apply or_congr_right
  apply or_congr_right
  split
  · simp [NonSimpleList, and_assoc]
  · constructor
    · intro h; contradiction
    · rintro ⟨_,_,_,_,_,rfl,_⟩
      rename_i f; exact (f _ _ _ _ _ rfl).elim

def Disjoint (xs ys : List JSString) := ∀ x ∈ xs, x ∉ ys

theorem disjoint (xs ys : List JSString) :
    xs.any ys.contains = false ↔ Disjoint xs ys := by
  simp [Disjoint,List.any_eq_false]

def BodyScope (body : Node) : Prop :=
  ∃ ls vs, lexicallyDeclaredNames body = .ok ls ∧ varDeclaredNames body = .ok vs ∧
    ls.Nodup ∧ Disjoint ls vs

theorem scope_iff (body : Node) : checkScope body = .ok () ↔ BodyScope body := by
  cases h : lexicallyDeclaredNames body <;>
    cases v : varDeclaredNames body <;>
    simp [checkScope,BodyScope,h,v,Bind.bind,Except.bind,pure,Pure.pure,Except.pure,
      throw,MonadExcept.throw,Disjoint]


/-- A local directive requires simplicity, even where uniqueness alone
would already follow from strictness or from the production. Inherited
strictness by itself does not constrain simplicity. -/
def Parameters (strict unique : Bool) (params body : Node) : Prop :=
  (hasUseStrictDirective body = true → simpleParameters params = true) ∧
  ∃ names ls, boundNames params = .ok names ∧ lexicallyDeclaredNames body = .ok ls ∧
    ((unique = true ∨ strict = true ∨ hasUseStrictDirective body = true ∨
      params.symbol = some .UniqueFormalParameters ∨ NonSimpleList params) → names.Nodup) ∧
    Disjoint names ls

theorem parameters_iff (strict unique : Bool) (params body : Node) :
    checkParameters strict unique params body = .ok () ↔ Parameters strict unique params body := by
  by_cases plain : hasUseStrictDirective body = true → simpleParameters params = true
  · have guard : (hasUseStrictDirective body && !simpleParameters params) = false := by
      cases hd : hasUseStrictDirective body <;> simp_all
    rw [Parameters, and_iff_right plain]
    cases n : boundNames params with
    | error => simp [checkParameters,guard,n,Bind.bind,Except.bind]
    | ok names =>
      have need := requires_iff (strict || hasUseStrictDirective body) params
      simp only [Bool.or_eq_true, or_assoc] at need
      simp only [← need, ← Bool.or_eq_true]
      cases u : (unique || GeneratorDefinition.requiresUniqueParameters
          (strict || hasUseStrictDirective body) params) <;>
        cases l : lexicallyDeclaredNames body <;>
        by_cases uniq : names.Nodup <;>
        simp [checkParameters,guard,n,l,uniq,u,Bind.bind,Except.bind,Pure.pure,
          Except.pure,throw,MonadExcept.throw,Disjoint]
  · have guard : (hasUseStrictDirective body && !simpleParameters params) = true := by
      cases hd : hasUseStrictDirective body <;> simp_all
    simp [checkParameters,guard,Parameters,plain,Bind.bind,Except.bind,throw,MonadExcept.throw]

/-- The generator checker applies the same scope conditions to the
wrapped body. Its label check also has to succeed. In particular, an
oversized unresolved label cannot produce success. -/
theorem generator_scope (g : GeneratorDefinition) :
    g.validBody = .ok true ↔ checkScope g.body = .ok () ∧ validLabels g.body = true := by
  rw [scope_iff]
  unfold GeneratorDefinition.validBody BodyScope
  cases lexicallyDeclaredNames g.body with
  | error => simp [Bind.bind,Except.bind]
  | ok locals =>
    cases varDeclaredNames g.body with
    | error => simp [Bind.bind,Except.bind]
    | ok vars =>
      by_cases nd : locals.Nodup <;> cases coll : locals.any vars.contains <;>
        cases validLabels g.body <;> cases StatementErrors.oversizedLabel g.body <;>
        simp [Bind.bind,Except.bind,Pure.pure,Except.pure,nd,coll,Disjoint] <;> simp_all

/-- Strictness can be inherited or introduced locally. The latter
still forbids an initializer even when all BoundNames are distinct. -/
theorem directive_rejects {params body : Node} (strict unique : Bool)
    (directive : hasUseStrictDirective body = true) (nonSimple : simpleParameters params = false) :
    checkParameters strict unique params body = .error .syntaxError := by
  simp only [checkParameters,directive,nonSimple,Bool.not_false,Bool.true_and,ite_true]; rfl

theorem inherited_ok {params body : Node} (unique : Bool)
    (off : hasUseStrictDirective body = false) :
    checkParameters true unique params body = .ok () ↔
    ∃ names ls, boundNames params = .ok names ∧ lexicallyDeclaredNames body = .ok ls ∧
      names.Nodup ∧ Disjoint names ls := by
  simp [parameters_iff,Parameters,off]

end Ecma262.Grammar.FunctionEarlyAudit
