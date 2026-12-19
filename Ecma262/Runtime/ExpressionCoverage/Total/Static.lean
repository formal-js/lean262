module

public import Ecma262.Runtime.ExpressionCoverage.Total.Site

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total
open Grammar ASI ScriptSyntax SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)
open FunctionLists

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Config} {k j : NT} {x y root : Node} {ctx : Context}
  {ts us vs : Grammar.Stream} {ρ σ τ : Env} {xs ys zs : List Node}
open Nested (Site)

def SmallerItems (x : Node) (test : Node → Bool := Nested.accepts) :=
  ∀ {us σ ys}, Below x (.production .StatementListItem us σ ys) →
    Labels.inspect .nesting (.production .StatementListItem us σ ys) {} = false →
    test (.production .StatementListItem us σ ys) = true

theorem staticBlock {test : Node → Bool}
    (site : Site ctx (.production .ClassStaticBlock ts ρ xs))
    (given : SmallerItems (.production .ClassStaticBlock ts ρ xs) test) :
    (StaticSeries.simple (.production .ClassStaticBlock ts ρ xs) ||
      Nested.blockItems test (.production .ClassStaticBlock ts ρ xs)) = true := by
  obtain ⟨c,p⟩ := generated site
  obtain ⟨r,m,h⟩ := row p rfl (by decide)
  change r ∈ [[.word [115,116,97,116,105,99],.word [123],.call .ClassStaticBlockBody [],.word [125]]] at m
  cases List.mem_singleton.mp m
  cases h with
  | word _ first =>
    cases first with
    | word _ second =>
      cases second with
      | call body last =>
        cases last with
        | word _ done =>
          cases done
          obtain ⟨_,_,_,rfl,wrapper⟩ := oneCall (j := .ClassStaticBlockStatementList)
            (args := []) body rfl (by decide) rfl
          rcases optionalList (args := [.off .Yield,.on .Await,.off .Return]) wrapper rfl (by decide) rfl with
            empty|⟨us,σ,ys,eq,sub⟩
          · cases empty; rfl
          · cases eq
            have safe := noJump (site.cert.labels ⟨[2],rfl⟩ (.inr rfl))
            change ((Labels.inspect .nesting (.production .StatementList us σ ys) {} || false) || false) = false at safe
            simp only [Bool.or_false] at safe
            refine Bool.or_eq_true_iff.mpr (.inr (listShape sub safe ?_))
            intro a α ns loc _ check
            apply given _ check
            exact ⟨(show Within _ (.production .StatementList us σ ys) from ⟨[2,0,0],rfl⟩).trans loc,
              Nat.lt_of_le_of_lt loc.le (by simp;omega)⟩

theorem noToken {t : Token} (p : Site ctx (.token k t xs)) : LexicalAudit.syntactic k = false := by
  obtain ⟨_,_,_,_,ok,found,_,_⟩ := p
  obtain ⟨_,_,parsed⟩ := ok.syntaxTree
  exact ModuleCoverage.Expressions.tokenGoal parsed found

end Ecma262.Runtime.ExpressionCoverage.Total
