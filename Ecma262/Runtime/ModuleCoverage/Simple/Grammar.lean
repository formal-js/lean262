module

public import Ecma262.Runtime.ModuleCoverage.Expressions
public import Ecma262.Runtime.StatementAudit.Action

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Simple
open Grammar ASI SourceCode ScriptSyntax ExportAudit
open ExpressionCoverage (Within child)
open StatementAudit (Chain Origin wrappers leaves)
open StatementAudit.Bindings (Retained)
open SourceAgreement.Localization.Layouts

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r : Realm} {opts : Options} {src : Source} {n x y : Node} {c : Config}
    {a : Article} {articles : List Article} {i : Nat}
    {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node}

private theorem parent (list : Articles n articles) (mem : a ∈ articles) :
    ∃ part, Within n part ∧ Item part a := by
  induction list with
  | first item =>
    cases List.mem_singleton.mp mem
    exact ⟨_,(child (.head _)).position,item⟩
  | more _ item ih =>
    rcases List.mem_append.mp mem with prev|last
    · obtain ⟨part,loc,old⟩ := ih prev
      exact ⟨_,(child (.head _)).position.trans loc,old⟩
    · cases List.mem_singleton.mp last
      exact ⟨_,(child (.tail _ (.head _))).position,item⟩

theorem item_parent (doc : Document n articles) (mem : (a,i) ∈ articles.zipIdx) :
    ∃ part, Within n part ∧ Item part a := by
  have m : a ∈ articles := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem)
  cases doc with
  | empty => contradiction
  | body list =>
    obtain ⟨_,loc,item⟩ := parent list m
    exact ⟨_,(child (.head _)).position.trans ((child (.head _)).position.trans loc),item⟩

/-- Carry the actual ModuleItem grammar arguments through refinement
and source-span restoration, including the top-level await setting. -/
theorem parameters (p : Retained c .ModuleItem
    (.production .ModuleItem ts ρ [.production .StatementListItem us σ xs])) :
    σ .Yield = false ∧ σ .Await = true ∧ σ .Return = false := by
  generalize eq : Node.production .ModuleItem ts ρ [.production .StatementListItem us σ xs] = y at p
  cases p with
  | @make env part rest raw refined lic step mask =>
    obtain ⟨row,m,fit⟩ := layout (by rfl) lic
    have change : ∃ ys, refined = .production .ModuleItem part env ys ∧ RefinesChildren c raw ys := by
      cases step with
      | unchanged => exact ⟨_,rfl,StatementAudit.unchanged _⟩
      | production sub => exact ⟨_,rfl,sub⟩
      | assignment _ _ context => simp [Supplemental.assignmentContext] at context
    obtain ⟨ys,rfl,sub⟩ := change
    change row ∈ [_,_,_] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    all_goals
      cases fit
      rename_i tail
      cases tail
      cases sub
      rename_i move done
      cases done
      cases move <;> cases eq <;> exact ⟨rfl,rfl,rfl⟩

theorem chain (p : Retained c .StatementListItem (.production .StatementListItem us σ xs))
    (off : σ .Return = false) :
    Chain c (Origin c) .StatementListItem (.production .StatementListItem us σ xs) := by
  generalize eq : Node.production .StatementListItem us σ xs = x at p ⊢
  cases p with
  | @make env _ _ _ _ lic step mask =>
    have flags : env .Return = false := by cases step <;> cases eq <;> exact off
    exact (StatementAudit.generated (.inl (by decide)) lic ⟨flags,by decide⟩).restored step mask

theorem ordinary (ok : Accepted .module (sourceFeatures r opts) src n)
    (doc : Document n articles) (member : (Article.ordinary x,i) ∈ articles.zipIdx) :
    Chain (ModuleBody.cfg r) (Origin (ModuleBody.cfg r)) .StatementListItem x := by
  obtain ⟨_,⟨path,pos⟩,item⟩ := item_parent doc member
  cases item
  have params := parameters (Expressions.retained ok.parsed pos)
  exact chain (Expressions.retained ok.parsed (ExpressionCoverage.occurrence_append pos
    (suffix := [0]) rfl)) params.2.2

end Ecma262.Runtime.ModuleCoverage.Simple
