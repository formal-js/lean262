module

public import Ecma262.Runtime.ExpressionCoverage.Total.Hoist

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total.Hoist
open Grammar ASI ScriptSyntax SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)
open FunctionLists
open Nested (Site)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Config} {k j : NT} {x y : Node} {ctx : Context}
  {ts us vs ws : Grammar.Stream} {ρ σ τ υ : Env} {xs ys zs : List Node}

theorem classOff (site : Site ctx (.production .Declaration ts ρ xs))
    (mem : Node.production .ClassDeclaration us σ ys ∈ xs) : σ .Default = false := by
  obtain ⟨cfg,p⟩ := generated site
  obtain ⟨a,m,tags⟩ := (layout p rfl (by decide)).row
  have hit : Tag.call .ClassDeclaration σ ∈ a.map (symbol cfg ρ) := by
    rw [← tags]
    exact List.mem_map_of_mem (f := tag) mem
  change a ∈ [_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl <;> cases List.mem_singleton.mp hit <;> rfl

private def signature : List Atom := [.word [99,108,97,115,115],
  .call .BindingIdentifier [.pass .Yield,.pass .Await],.call .ClassTail [.pass .Yield,.pass .Await]]

private theorem licensed (p : Licensed c .ClassDeclaration ρ ts us xs) (off : ρ .Default = false) :
    Fits c ρ signature xs := by
  obtain ⟨r,m,guard,_,d,rfl⟩ := p
  change r ∈ rulesClassDeclaration at m
  simp only [rulesClassDeclaration,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · obtain ⟨_,hit,fit⟩ := fits d rfl
    cases List.mem_singleton.mp hit
    exact fit
  · exact False.elim (Bool.noConfusion (off.symm.trans (guard .Default true (.head _))))

/-- Once Declaration disables Default, the anonymous class production
is excluded by the actual rule condition before ASI and refinements. -/
private theorem classRow (p : Retained c .ClassDeclaration (.production .ClassDeclaration ts ρ xs))
    (off : ρ .Default = false) : Row c signature xs := by
  generalize eq : Node.production .ClassDeclaration ts ρ xs = z at p
  cases p with
  | @make σ u rest ys refined lic step mask =>
    have same : ρ = σ := by cases step <;> cases eq <;> rfl
    cases same
    have fit := licensed lic off
    cases step with
    | unchanged =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact StatementAudit.Bindings.project fit (StatementAudit.unchanged _) mask
    | production below =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact StatementAudit.Bindings.project fit below mask
    | assignment _ _ ctx => simp [Supplemental.assignmentContext] at ctx

theorem localClass (site : Site ctx (.production .StatementListItem ts ρ
    [.production .Declaration us σ [.production .ClassDeclaration vs τ xs]])) :
    Nested.localClass (.production .StatementListItem ts ρ
      [.production .Declaration us σ [.production .ClassDeclaration vs τ xs]]) = true := by
  have decl := site.down ⟨[0],rfl⟩
  obtain ⟨_,p⟩ := generated (site.down ⟨[0,0],rfl⟩)
  have h := classRow p (classOff decl (.head _))
  cases h with | word _ more =>
  cases more with | call _ more =>
  cases more with | call _ more =>
  cases more
  obtain ⟨_,bound,_⟩ := binding (site.down ⟨[0,0,1],rfl⟩)
  simp only [Nested.localClass,bound]
  rfl

end Ecma262.Runtime.ExpressionCoverage.Total.Hoist
