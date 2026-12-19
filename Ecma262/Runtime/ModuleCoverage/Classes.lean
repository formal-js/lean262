module

public import Ecma262.Runtime.ModuleCoverage.Classes.Declaration
public import Ecma262.Runtime.ModuleCoverage.Operands

@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Classes
open Grammar SourceCode ScriptSyntax ExpressionCoverage AnnexC ExportAudit
open ExpressionCoverage.Classes.Methods (children)
open Expressions (context)
open Bindings (Body)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r : Realm} {opts : Options} {src : Source} {n x : Node}
    {ts : Grammar.Stream} {ρ : Env} {xs : List Node}
    {a : Article} {articles : List Article} {i : Nat}

def declaration : Node → Bool
  | .production .Declaration _ _ [.production .ClassDeclaration ..] => true
  | _ => false

/-- An ordinary or named export goes through Declaration. A default
export places ClassDeclaration directly after the two keywords. -/
def supported : Node → Bool
  | .production .StatementListItem _ _ [d]
  | .production .ExportDeclaration _ _ [.terminal _,d] => declaration d
  | .production .ExportDeclaration _ _ [.terminal _,.terminal _,.production .ClassDeclaration ..] => true
  | _ => false

theorem body (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .ClassDeclaration ts ρ xs))
    (cover : Operands.covers n = true) : Body r opts (.production .ClassDeclaration ts ρ xs) := by
  have ih : Smaller (context r opts) (.production .ClassDeclaration ts ρ xs) :=
    fun _ sub => Operands.supply ok cover _ (pos.trans sub.position)
  have ready := children (ctx := context r opts) ih (Operands.methods ok pos cover ih)
    (ExpressionCoverage.StaticSeries.Resources.blocks (ctx := context r opts) (CheckedTree.of_accepted ok) pos rfl ih (Script.blocks cover pos)
        (.inr rfl) rfl)
  intro path
  obtain ⟨_,_,_,_,_,code,_⟩ := translation ok pos ready path
  exact ⟨_,code,rfl,rfl⟩

theorem wrapped (ok : Accepted .module (sourceFeatures r opts) src n) (pos : Within n x)
    (cover : Operands.covers n = true) (test : declaration x = true) : Body r opts x := by
  unfold declaration at test
  split at test
  · exact (body ok (pos.child (.head _)).position cover).wrap (by decide)
  · contradiction

theorem ready (ok : Accepted .module (sourceFeatures r opts) src n)
    (doc : Document n articles) (member : (a,i) ∈ articles.zipIdx)
    (cover : Operands.covers n = true) (test : supported a.node = true) : Ready r opts i a := by
  obtain ⟨⟨_,item⟩,whereIs⟩ := Expressions.at_item doc member
  have pos : Within n a.node := ⟨_,whereIs⟩
  cases item with
  | imported => contradiction
  | ordinary =>
    simp only [Article.node,supported] at test
    split at test
    · rename_i eq
      cases eq
      have compiled := wrapped ok (pos.child (.head _)).position cover test
      refine ⟨⟨_,_,_,rfl⟩,?_⟩
      exact (compiled.wrap (by decide)).statement ok pos rfl
    all_goals first | contradiction | rename_i eq; cases eq
  | exported decl =>
    cases decl with
    | fromModule | withAttributes | localList | defaultExpression => contradiction
    | direct tag =>
      have sub := (pos.child (.tail _ (.head _))).position
      exact (wrapped ok sub cover test).statement ok sub (by rcases tag with rfl|rfl <;> rfl)
    | defaultDeclaration tag =>
      rcases tag with rfl|rfl
      · contradiction
      · have sub := (pos.child (.tail _ (.tail _ (.head _)))).position
        exact (body ok sub cover).statement ok sub rfl

end Ecma262.Runtime.ModuleCoverage.Classes
