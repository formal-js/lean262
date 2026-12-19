module

public import Ecma262.Runtime.StatementAudit.BindingPatterns.Spelling
public import Ecma262.Runtime.StatementAudit.Hoistable.Identifier
public import Ecma262.Runtime.StatementAudit.BindingsCore
public import Ecma262.Runtime.ExpressionCoverage.Functions.Binding
public import Ecma262.Runtime.ExpressionCoverage.Patterns.Build

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.BindingPatterns
open Grammar ASI ExpressionCoverage
open Bindings (Retained)
open SourceAgreement.Localization

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {c : Config} {ctx : Context} {ts us : Grammar.Stream} {ρ σ : Env}
    {x y top : Node} {xs ys : List Node}

private theorem identifierName
    (d : Derivation c (productions c) σ [.token .IdentifierName []] us rest) :
    Spelling c [.production .Identifier ts σ d.forest] := by
  cases d with
  | token tSub last =>
    cases last
    obtain ⟨q,eq⟩ := lexical tSub
    simp only [Derivation.forest,eq]
    exact .name q

private theorem actual (p : Licensed c .BindingIdentifier ρ ts rest xs) : Spelling c xs := by
  obtain ⟨_,m,_,_,d,rfl⟩ := p
  generalize ts ++ rest = stream at d
  change _ ∈ rulesBindingIdentifier at m
  simp only [rulesBindingIdentifier,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · cases d with
    | call rule _ sub _ last =>
      cases last
      change _ ∈ rulesIdentifier at rule
      cases List.mem_singleton.mp rule
      exact identifierName sub
  · cases d with
    | word w more => cases more; exact .yieldWord (by simp [spelling,w])
  · cases d with
    | word w more => cases more; exact .awaitWord (by simp [spelling,w])

private theorem fixed (h : Refines c (.production .Identifier ts ρ xs) y)
    (tok : xs = [.token .IdentifierName t names]) :
    y = .production .Identifier ts ρ xs := by
  cases h with
  | unchanged => rfl
  | production below =>
    subst xs
    cases below with
    | cons first last => cases last; cases first; rfl
  | assignment _ _ ctx => simp [Supplemental.assignmentContext] at ctx

private theorem preserved (p : Spelling c xs) (h : RefinesChildren c xs ys)
    (ms : List Bool) : Spelling c (LegacyAudit.restored ms ys) := by
  cases p with
  | name d =>
    cases h with
    | cons first last =>
      cases last
      rw [fixed first rfl]
      exact .name d
  | yieldWord w =>
    cases h with
    | cons first last => cases last; cases first; exact .yieldWord w
  | awaitWord w =>
    cases h with
    | cons first last => cases last; cases first; exact .awaitWord w

theorem spelling_of_retained (p : Retained c .BindingIdentifier
    (.production .BindingIdentifier ts ρ xs)) : Spelling c xs := by
  generalize eq : Node.production .BindingIdentifier ts ρ xs = y at p
  cases p with
  | make lic step mask =>
    cases step with
    | unchanged =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact preserved (actual lic) (unchanged _) _
    | production below =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact preserved (actual lic) below _
    | assignment _ _ context => simp [Supplemental.assignmentContext] at context

/-- The identifier decoder uses the restored span for the two keyword
productions. Actual ASI paths preserve those words. -/
def Aligned (top : Node) :=
  ∀ y, Within top y → y.symbol = some .BindingIdentifier →
    ∀ ns, boundNames y = .ok ns →
    ∃ name, ns = [name] ∧ identifierStringValue y = some name

theorem aligned (p : RefinedText c goal args src x) (pos : Within x top) : Aligned top := by
  intro y below tag ns bound
  obtain ⟨_,found⟩ := pos.trans below
  exact Hoistable.id_same p found tag bound

theorem identifier (p : Input ctx .BindingIdentifier x)
    (strict : (ctx.cfg.strict || ctx.cfg.moduleGoal) = ctx.cfg.strict)
    (pos : Within top x) (agree : Aligned top) (path : List Nat) :
    ∃ n, boundNames x = .ok [n] ∧ Patterns.Gives ctx path x (.name n) := by
  obtain ⟨ts,ρ,xs,rfl⟩ := p.shape
  have mode : StrictMode.mode ctx.cfg.strict (.production .BindingIdentifier ts ρ xs) =
      ctx.cfg.strict := by cases ctx.cfg.strict <;> rfl
  have checked := p.valid.here.2
  rw [mode] at checked
  obtain ⟨valid,name,read⟩ := bindingChecks checked
  obtain ⟨ns,bound⟩ := (spelling_of_retained p.generated).bound read
  obtain ⟨n,rfl,decode⟩ := agree _ pos rfl ns bound
  exact ⟨n,bound,DeclarationAudit.compile_id (by rw [strict];exact valid) valid decode⟩

end Ecma262.Runtime.StatementAudit.BindingPatterns
