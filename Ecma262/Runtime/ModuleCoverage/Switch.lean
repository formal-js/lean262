module

public import Ecma262.Runtime.ModuleCoverage.Switch.Block

@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Switch
open Grammar SourceCode AnnexC ScriptSyntax ExportAudit
open ExpressionCoverage (Within)
open StatementAudit (Focus Site Origin Direct Items Order)
open StatementAudit.Switch (Inputs Clean allParts compiled web result)
open LoopAudit
open Grammar.Declarations

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {r : Realm} {opts : Options} {src : Source} {n x y z : Node} {c cfg : Config}
    {s : Site} {a : Article} {articles : List Article} {i : Nat} {path pos : List Nat}
    {k : NT} {ts us vs : Grammar.Stream} {ρ σ τ : Env} {xs ys : List Node}

def switchTest : Node → Bool
  | .production .SwitchStatement _ _ [.terminal _,.terminal _,.production .Expression ..,.terminal _,
      b@(.production .CaseBlock ..)] => blockTest b
  | _ => false

def supported : Node → Bool
  | .production .StatementListItem _ _ [.production .Statement _ _
      [.production .BreakableStatement _ _ [x]]] => switchTest x
  | _ => false

/-- A switch introduces one lexical scope, consumes the unlabelled breaks
from its clauses, and propagates the variable declarations in source order. -/
theorem switchBody (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n x) (supply : Operands.Supply r opts n)
    (test : switchTest x = true) : Bindings.Body r opts x := by
  unfold switchTest at test
  split at test
  · intro path
    obtain ⟨e,good⟩ := Branches.guard ok (pos.child (.tail _ (.tail _ (.head _)))).position
      supply (2::path)
    obtain ⟨ps,cases,done,names⟩ := assembleBlock ok
      (pos.child (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).position supply test (4::path)
    refine ⟨result r (ModuleBody.cfg r) e ps cases,?_,rfl,names.flags.1⟩
    exact (compiled (by decide) (checked ok pos) (.word (.word (.call good (.word (.call done .done)))))
      (.inl ⟨_,_,rfl⟩)).trans rfl
  · contradiction

theorem itemBody (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n x) (supply : Operands.Supply r opts n)
    (test : supported x = true) : Bindings.Body r opts x := by
  unfold supported at test
  split at test
  · have loc := (((pos.child (.head _)).position.child (.head _)).position.child (.head _)).position
    exact (((switchBody ok loc supply test).wrap (by decide)).wrap (by decide)).wrap (by decide)
  · contradiction

theorem ready (ok : Accepted .module (sourceFeatures r opts) src n)
    (doc : Document n articles) (member : (a,i) ∈ articles.zipIdx)
    (supply : Operands.Supply r opts n) (test : supported a.node = true) : Ready r opts i a := by
  obtain ⟨⟨_,item⟩,found⟩ := Expressions.at_item doc member
  cases item with
  | imported => contradiction
  | exported decl => cases decl <;> contradiction
  | ordinary =>
    exact ⟨⟨_,_,_,rfl⟩,(itemBody ok ⟨_,found⟩ supply test).statement ok ⟨_,found⟩ rfl⟩

end Ecma262.Runtime.ModuleCoverage.Switch
