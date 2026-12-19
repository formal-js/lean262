module

public import Ecma262.Runtime.ExpressionCoverage.Total.Checked
public import Ecma262.Runtime.ExpressionCoverage.Total.HoistClass
public import Ecma262.Runtime.ExpressionCoverage.Total.HoistLabels
public import Ecma262.Runtime.ExpressionCoverage.Total.Lexical

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total
open Grammar ASI ScriptSyntax SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)
open FunctionLists

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Config} {k j : NT} {x y root : Node} {ctx : Context}
  {ts us vs : Grammar.Stream} {ρ σ τ : Env} {xs ys zs : List Node}
open Nested (Site eligible)
variable {l : Labels.Context}

abbrev traverses (l : Labels.Context) := Flow.treeUsing eligible true l.inIteration

def Shorter (x : Node) : Prop :=
  ∀ {a α zs} {q : Labels.Context}, Below x (.production .Statement a α zs) →
    Labels.inspect .nesting (.production .Statement a α zs) q = false →
    q.inSwitch = false → isLabelledFunction (.production .Statement a α zs) = false →
    traverses q (.production .Statement a α zs) = true

theorem Shorter.down (ih : Shorter x) (loc : Within x y) : Shorter y :=
  fun pos => ih (loc.below pos)

theorem declaration (site : Site ctx (.production .StatementListItem ts ρ
    [.production .Declaration us σ xs])) :
    let item := Node.production .StatementListItem ts ρ [.production .Declaration us σ xs]
    StaticSeries.Resources.declaration item = true ∨ Nested.special item = true := by
  obtain ⟨_,p⟩ := generated (site.down ⟨[0],rfl⟩)
  obtain ⟨a,m,h⟩ := row p rfl (by decide)
  change a ∈ [_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl <;> cases h <;> rename_i last <;> cases last
  · exact .inr (by simp [Nested.special,Hoist.declaration site])
  · exact .inr (by simp [Nested.special,Hoist.localClass site])
  · exact .inl (lexical site)

theorem entry (site : Site ctx (.production .StatementListItem ts ρ xs))
    (safe : Labels.inspect .nesting (.production .StatementListItem ts ρ xs) l = false)
    (off : l.inSwitch = false) (ih : Shorter (.production .StatementListItem ts ρ xs)) :
    traverses l (.production .StatementListItem ts ρ xs) = true := by
  obtain ⟨_,p⟩ := generated site
  obtain ⟨a,m,h⟩ := row p rfl (by decide)
  change a ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl <;> cases h <;> rename_i last <;> cases last
  · rw [traverses,Flow.treeUsing]
    rename_i ys us σ _
    cases yes : isLabelledFunction (.production .Statement us σ ys)
    · exact Bool.or_eq_true_iff.mpr (.inl (ih ((Within.self _).child (.head _))
        (Bool.or_eq_false_iff.mp safe).1 off yes))
    · have extra := Hoist.labelled site yes
      exact Bool.or_eq_true_iff.mpr (.inr (by simp [Nested.eligible,Node.symbol,Nested.special,extra]))
  · rcases declaration site with ordinary|special
    · rw [traverses,Flow.treeUsing,ordinary];rfl
    · rw [traverses,Flow.treeUsing]
      exact Bool.or_eq_true_iff.mpr (.inr special)

end Ecma262.Runtime.ExpressionCoverage.Total
