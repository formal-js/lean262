module

public import Ecma262.Runtime.ModuleCoverage.Bindings.Declaration
public import Ecma262.Runtime.ModuleCoverage.Simple

@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Bindings
open Grammar SourceCode ScriptSyntax AnnexC ExportAudit
open ExpressionCoverage (Within)
open StatementAudit (compile_wrapper wrappers descend)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {opts : Options} {n x y : Node} {src : Source} {k : NT}
    {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node} {i : Nat}
    {articles : List Article} {a : Article}

def Body (r : Realm) (opts : Options) (x : Node) :=
  ∀ path, ∃ b, DeclarationAudit.compile r opts (ModuleBody.cfg r) path x = .ok (.body b) ∧ Good b

theorem Body.wrap (p : Body r opts x) (m : k ∈ wrappers) :
    Body r opts (.production k ts ρ [x]) := by
  intro path
  obtain ⟨b,code,good⟩ := p (0::path)
  refine ⟨b,?_,good⟩
  have same : descend k false = false := by unfold descend; split <;> rfl
  have h := compile_wrapper m x ts ρ r opts path (ModuleBody.cfg r) false
  rw [same] at h
  exact h.trans code

theorem Body.statement (p : Body r opts x) (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n x) (tail : Tail.functionRoot true x = false) :
    ModuleCoverage.statement r opts i x := by
  obtain ⟨b,done,good⟩ := p [i]
  obtain ⟨_,found⟩ := pos
  have complete := (Expressions.valid ok found).complete
  have ready : runtimeCoversReady x = true := by
    rw [runtimeCoversReady_eq]
    rwa [Supplemental.normalize_complete complete]
  refine ⟨b,?_,good⟩
  unfold translateBody
  rw [ready]
  change LoopAudit.compile r opts x [i] (ModuleBody.cfg r) (Tail.functionRoot true x) = _
  rw [tail]
  exact done

def direct : Node → Bool
  | (.production .VariableStatement ..) => true
  | .production .Declaration _ _ [(.production .LexicalDeclaration ..)] => true
  | _ => false

def supported : Node → Bool
  | .production .StatementListItem _ _ [.production .Statement _ _ [(.production .VariableStatement ..)]] => true
  | .production .StatementListItem _ _ [d@(.production .Declaration ..)] => direct d
  | .production .ExportDeclaration _ _ [.terminal _,d] => direct d
  | _ => false

theorem beginSite (ok : Accepted .module (sourceFeatures r opts) src n) (loc : Within n x)
    (supply : Operands.Supply r opts n) : Site r opts n x x :=
  ⟨loc,.self _,StatementAudit.BindingPatterns.Ready.of_smaller rfl
    (StatementAudit.BindingPatterns.aligned ok.parsed loc)
    (fun _ b => supply _ (loc.trans b.position))⟩

theorem var_body (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .VariableStatement ts ρ xs))
    (supply : Operands.Supply r opts n) :
    Body r opts (.production .VariableStatement ts ρ xs) := by
  intro path
  obtain ⟨_,_,done⟩ := variableStatement ok (beginSite ok pos supply) path
  exact ⟨_,done,rfl,rfl⟩

theorem direct_body (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n x) (supply : Operands.Supply r opts n) (test : direct x = true) : Body r opts x := by
  unfold direct at test
  split at test
  · exact var_body ok pos supply
  · apply Body.wrap _ (by decide)
    intro path
    obtain ⟨_,_,_,done⟩ := lexical ok (beginSite ok (pos.child (.head _)).position supply) path
    exact ⟨_,done,rfl,rfl⟩
  · contradiction

theorem ordinary_body (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .StatementListItem ts ρ xs))
    (supply : Operands.Supply r opts n)
    (test : supported (.production .StatementListItem ts ρ xs) = true) :
    Body r opts (.production .StatementListItem ts ρ xs) := by
  unfold supported at test
  split at test
  · rename_i eq
    cases eq
    apply Body.wrap _ (by decide)
    apply Body.wrap _ (by decide)
    exact var_body ok ((pos.child (.head _)).position.child (.head _)).position supply
  · rename_i eq
    cases eq
    exact (direct_body ok (pos.child (.head _)).position supply test).wrap (by decide)
  · rename_i eq
    cases eq
  · contradiction

theorem ready (ok : Accepted .module (sourceFeatures r opts) src n)
    (doc : Document n articles) (member : (a,i) ∈ articles.zipIdx)
    (supply : Operands.Supply r opts n)
    (test : supported a.node = true) : Ready r opts i a := by
  obtain ⟨⟨_,item⟩,whereIs⟩ := Expressions.at_item doc member
  have pos : Within n a.node := ⟨_,whereIs⟩
  cases item with
  | imported => contradiction
  | ordinary => exact ⟨⟨_,_,_,rfl⟩,(ordinary_body ok pos supply test).statement ok pos rfl⟩
  | exported decl =>
    cases decl with
    | direct tag =>
      have sub := (pos.child (.tail _ (.head _))).position
      exact (direct_body ok sub supply test).statement ok sub (by rcases tag with rfl|rfl <;> rfl)
    | _ => contradiction

end Ecma262.Runtime.ModuleCoverage.Bindings
