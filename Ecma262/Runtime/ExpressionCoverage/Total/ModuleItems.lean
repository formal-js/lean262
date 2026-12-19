module

public import Ecma262.Runtime.ExpressionCoverage.Total.ModuleLabels

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total
open Grammar ASI ScriptSyntax SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)
open FunctionLists

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Config} {k j : NT} {x y root : Node} {ctx : Context}
  {ts us vs : Grammar.Stream} {ρ σ τ : Env} {xs ys zs : List Node}
namespace Modules
open Nested (Site)
open SourceCode ExportAudit
variable {r : Realm} {opts : Options} {src : Source}

theorem other (h : ModuleCoverage.Fragment.nonStatement x = true) :
    ModuleCoverage.Fragment.item x = true := by
  simp [ModuleCoverage.Fragment.item,h]

private theorem binding (h : ModuleCoverage.Bindings.supported x = true) :
    ModuleCoverage.Fragment.item x = true := by
  simp [ModuleCoverage.Fragment.item,h]

private theorem declared (h : ModuleCoverage.Functions.Directive.supported x = true) :
    ModuleCoverage.Fragment.item x = true := by
  simp [ModuleCoverage.Fragment.item,h]

private theorem classItem (h : ModuleCoverage.Classes.supported x = true) :
    ModuleCoverage.Fragment.item x = true := by
  simp [ModuleCoverage.Fragment.item,h]

private theorem flowItem (h : ModuleCoverage.Flow.supported x = true) :
    ModuleCoverage.Fragment.item x = true := by
  simp [ModuleCoverage.Fragment.item,h]


private theorem declaration (site : Site ctx (.production .Declaration ts ρ xs))
    (bind : ModuleCoverage.Bindings.direct (.production .Declaration ts ρ xs) = true →
      ModuleCoverage.Bindings.supported x = true)
    (fn : ModuleCoverage.Functions.Wrappers.declaration ModuleCoverage.Functions.Directive.function
        (.production .Declaration ts ρ xs) = true → ModuleCoverage.Functions.Directive.supported x = true)
    (cls : ModuleCoverage.Classes.declaration (.production .Declaration ts ρ xs) = true →
      ModuleCoverage.Classes.supported x = true) :
    ModuleCoverage.Fragment.item x = true := by
  obtain ⟨_,p⟩ := generated site
  obtain ⟨a,m,h⟩ := row p rfl (by decide)
  change a ∈ [_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  all_goals cases h <;> rename_i last <;> cases last
  · exact declared (fn (hoist (site.down ⟨[0],rfl⟩)))
  · exact classItem (cls rfl)
  · exact binding (bind rfl)

theorem ordinary (md : ctx.cfg.moduleGoal = true)
    (site : Site ctx (.production .StatementListItem ts ρ xs))
    (safe : Labels.inspect .nesting (.production .StatementListItem ts ρ xs) {} = false) :
    ModuleCoverage.Fragment.item (.production .StatementListItem ts ρ xs) = true := by
  obtain ⟨_,p⟩ := generated site
  obtain ⟨a,m,h⟩ := row p rfl (by decide)
  change a ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  all_goals cases h <;> rename_i last <;> cases last
  · have sub := site.down ⟨[0],rfl⟩
    exact flowItem (control cleared sub (Bool.or_eq_false_iff.mp safe).1 (plain md sub))
  · exact declaration (site.down ⟨[0],rfl⟩) id id id

theorem exported {form : Form} (site : Site ctx x) (d : Declaration x form) :
    ModuleCoverage.Fragment.item x = true := by
  cases d with
  | fromModule h | withAttributes h | localList h => cases h <;> exact other rfl
  | defaultExpression => exact other rfl
  | direct tag =>
    rcases tag with rfl|rfl
    · exact binding rfl
    · exact declaration (site.down ⟨[1],rfl⟩) id id id
  | defaultDeclaration tag =>
    rcases tag with rfl|rfl
    · exact declared (hoist (site.down ⟨[2],rfl⟩))
    · exact classItem rfl

end Modules
end Ecma262.Runtime.ExpressionCoverage.Total
