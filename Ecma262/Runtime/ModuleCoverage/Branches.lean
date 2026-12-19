module

public import Ecma262.Runtime.ModuleCoverage.Branches.Grammar
public import Ecma262.Runtime.ModuleCoverage.Bindings.Wrappers

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Branches
open Grammar ASI SourceCode AnnexC ScriptSyntax ExportAudit
open StatementAudit (simpleKinds)
open StatementAudit.Conditional (one two lowered)
open ExpressionCoverage (Within)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r : Realm} {opts : Options} {src : Source} {n x y z : Node} {c : Config}
    {a : Article} {articles : List Article} {i : Nat} {path : List Nat}
    {k : NT} {ts us vs kw lp rp sep : Grammar.Stream} {ρ σ τ : Env} {xs ys : List Node}

open Bindings (Body)

theorem checked (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .IfStatement ts ρ xs)) :
    LoopAudit.accepted r opts (ModuleBody.cfg r) (.production .IfStatement ts ρ xs) = .ok () := by
  obtain ⟨_,found⟩ := pos
  simpa [LoopAudit.accepted,ModuleBody.cfg,Entry.config,Entry.goal,sourceFeatures]
    using (module_at ok found).statement

theorem guard (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .Expression us σ ys))
    (supply : Operands.Supply r opts n) (base : List Nat) :
    ∃ e, LoopAudit.compile r opts (.production .Expression us σ ys) base (ModuleBody.cfg r) false =
      .ok (.expr e) := by
  obtain ⟨_,found⟩ := pos
  exact ((supply _ ⟨_,found⟩).typed (by decide) (by decide)
    (Expressions.input ok found)).expression base false

private theorem ordinary (tag : x.symbol = some .Statement)
    (code : Body r opts x) (base : List Nat) :
    ∃ b, lowered r opts (ModuleBody.cfg r) x base = .ok (.body b) ∧ Good b := by
  obtain ⟨b,done,good⟩ := code base
  refine ⟨b,?_,good⟩
  change LoopAudit.compile r opts x base (ModuleBody.cfg r) false = _ at done
  rw [lowered,done]
  simp only [Bind.bind,Except.bind,ifArm,Option.any,tag]
  rfl

theorem leaf (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production k ts ρ xs)) (supply : Operands.Supply r opts n)
    (kind : k ∈ simpleKinds ∨ k = .VariableStatement) :
    Body r opts (.production k ts ρ xs) := by
  rcases kind with kind|rfl
  · intro path
    obtain ⟨_,found⟩ := pos
    have form := simple (Expressions.retained ok.parsed found) kind
    obtain ⟨act,run⟩ := Simple.action_with ok found form supply path
    exact ⟨_,run.compiled,rfl,rfl⟩
  · exact Bindings.var_body ok pos supply

private theorem single (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .IfStatement ts ρ (one kw lp (.production .Expression us σ ys) rp x)))
    (supply : Operands.Supply r opts n) (left : x.symbol = some .Statement) (yes : Body r opts x) :
    Body r opts (.production .IfStatement ts ρ (one kw lp (.production .Expression us σ ys) rp x)) := by
  intro path
  obtain ⟨e,test⟩ := guard ok (pos.child (.tail _ (.tail _ (.head _)))).position supply (2::path)
  obtain ⟨b,run,br,ct⟩ := ordinary left yes (4::path)
  refine ⟨_,StatementAudit.Conditional.compileOne (checked ok pos) test run,?_⟩
  simp [Good,ScriptBody.nested,br,ct]

private theorem double (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .IfStatement ts ρ
      (two kw lp (.production .Expression us σ ys) rp x sep y)))
    (supply : Operands.Supply r opts n) (left : x.symbol = some .Statement) (yes : Body r opts x)
    (right : y.symbol = some .Statement) (no : Body r opts y) :
    Body r opts (.production .IfStatement ts ρ (two kw lp (.production .Expression us σ ys) rp x sep y)) := by
  intro path
  obtain ⟨e,test⟩ := guard ok (pos.child (.tail _ (.tail _ (.head _)))).position supply (2::path)
  obtain ⟨b,run,br,ct⟩ := ordinary left yes (4::path)
  obtain ⟨b',run',br',ct'⟩ := ordinary right no (6::path)
  refine ⟨_,StatementAudit.Conditional.compileTwo (checked ok pos) test run run',?_⟩
  simp [Good,ScriptBody.nested,ScriptBody.list,br,ct,br',ct']

theorem body (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n x) (supply : Operands.Supply r opts n) (form : Arm x) : Body r opts x := by
  induction form with
  | leaf kind => exact (leaf ok (pos.child (.head _)).position supply kind).wrap (by decide)
  | single yes ih =>
    have inside := (pos.child (.head _)).position
    have l := ih (inside.child (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).position
    exact (single ok inside supply yes.tag l).wrap (by decide)
  | double yes no ih ih' =>
    have inside := (pos.child (.head _)).position
    have l := ih (inside.child (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).position
    have h := ih' (inside.child (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))).position
    exact (double ok inside supply yes.tag l no.tag h).wrap (by decide)

theorem ready (ok : Accepted .module (sourceFeatures r opts) src n)
    (doc : Document n articles) (member : (a,i) ∈ articles.zipIdx)
    (supply : Operands.Supply r opts n) (test : supported a.node = true) : Ready r opts i a := by
  obtain ⟨⟨_,item⟩,found⟩ := Expressions.at_item doc member
  have pos : Within n a.node := ⟨_,found⟩
  cases item with
  | imported => contradiction
  | exported decl => cases decl <;> contradiction
  | ordinary =>
    simp only [Article.node,supported] at test
    split at test
    · rename_i eq
      cases eq
      have inner := body ok (pos.child (.head _)).position supply (arm_of_test test)
      exact ⟨⟨_,_,_,rfl⟩,(Bindings.Body.wrap inner (by decide)).statement ok pos rfl⟩
    · contradiction

end Ecma262.Runtime.ModuleCoverage.Branches
