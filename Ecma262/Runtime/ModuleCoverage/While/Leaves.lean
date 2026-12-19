module

public import Ecma262.Runtime.ModuleCoverage.While.Data

@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.While
open Grammar Declarations ScriptSyntax SourceCode LoopAudit
open ExpressionCoverage (Within)
open StatementAudit (namesOnly compile_wrapper)
open StatementAudit.Blocks (Normal lex vars legacy result)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {src : Source} {n x y z : Node} {c : Config}
    {k : NT} {ts us vs ws kw lp rp colon sep semi : Grammar.Stream} {ρ σ τ υ : Env}
    {xs ys zs : List Node} {path : List Nat} {close : Bool} {ps : List ScriptBody} {b : ScriptBody}


theorem simple (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production k us σ xs)) (supply : Operands.Supply r opts n)
    (kind : k ∈ StatementAudit.simpleKinds) :
    Code r opts false (.production .Statement ts ρ [.production k us σ xs]) := by
  intro path
  obtain ⟨_,atLeaf⟩ := pos
  have form := Branches.simple (Expressions.retained ok.parsed atLeaf) kind
  obtain ⟨act,run⟩ := Simple.action_with ok atLeaf form supply (0::path)
  refine ⟨StatementAudit.plain act,[],?_,?_,Exported.empty,rfl,by simp⟩
  · rw [compile_wrapper (by decide)]
    exact run.compiled
  · cases form <;> rfl

theorem varStmt (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .VariableStatement us σ xs))
    (supply : Operands.Supply r opts n) :
    Code r opts false (.production .Statement ts ρ [.production .VariableStatement us σ xs]) := by
  intro path
  have site := Bindings.beginSite ok pos supply
  obtain ⟨_,_,_,_,_,rfl,word,_⟩ := StatementAudit.Bindings.var_shape (site.input ok).generated
  obtain ⟨items,code,scope⟩ := Blocks.entries ok (site.child (.tail _ (.head _))) (1::0::path)
  obtain ⟨ds,sc,correct⟩ := scope rfl
  have exp : Exported ds (variables true items).variables := by
    constructor
    · intro d h
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact ⟨i.1,rfl⟩
    · rw [correct]
      simp only [variables,DeclarationAudit.names,Except.ok.injEq]
      clear code scope correct
      induction items with
      | nil => rfl
      | cons j l ih => simp [IR.VarDecl.names,ih]
  refine ⟨variables true items,ds,?_,?_,exp,exp.clean rfl rfl,by simp⟩
  · rw [compile_wrapper (by decide)]
    exact (DeclarationAudit.compile_var word code).2
  · unfold namesOnly
    change (do return Scopes.same (← scopes _).normal.onlyVars : Declarations.Result) = _
    erw [sc]; rfl

theorem empty_block (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .Block vs τ [.terminal lp,.terminal rp])) :
    Code r opts false (.production .Statement ts ρ [.production .BlockStatement us σ
      [.production .Block vs τ [.terminal lp,.terminal rp]]]) := by
  intro path
  refine ⟨result (legacy r (ModuleBody.cfg r)) [],[],?_,rfl,Exported.empty,rfl,by simp⟩
  rw [compile_wrapper (by decide)]
  exact StatementAudit.Blocks.enclose (Blocks.empty ok pos)

theorem name (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .LabelIdentifier vs τ xs)) :
    ∃ label, LabelAudit.decode (ModuleBody.cfg r) (.production .LabelIdentifier vs τ xs) = .ok label := by
  obtain ⟨_,found⟩ := pos
  have primary := (AnnexC.module_at ok found).primary
  simp only [ExpressionErrors.checkPrimary] at primary
  split at primary <;> try contradiction
  rename_i allowed
  cases value : identifierStringValue (.production .LabelIdentifier vs τ xs) with
  | none => rw [value] at primary; contradiction
  | some label =>
    refine ⟨label,?_⟩
    unfold LabelAudit.decode
    erw [ite_eq_left allowed,value]

theorem jump (kind : k = .BreakStatement ∨ k = .ContinueStatement) :
    Code r opts false (.production .Statement ts ρ
      [.production k us σ [.terminal kw,.terminal semi]]) := by
  intro path
  rcases kind with rfl|rfl
  · exact ⟨{code := .break none,freeBreak := true},[],rfl,rfl,Exported.empty,rfl,by simp⟩
  · exact ⟨{code := .continue none,freeContinue := true},[],rfl,rfl,Exported.empty,rfl,by simp⟩

theorem named_jump (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .LabelIdentifier vs τ xs))
    (kind : k = .BreakStatement ∨ k = .ContinueStatement) :
    Code r opts false (.production .Statement ts ρ
      [.production k us σ [.terminal kw,.production .LabelIdentifier vs τ xs,.terminal semi]]) := by
  intro path
  obtain ⟨label,read⟩ := name ok pos
  have id : compile r opts (.production .LabelIdentifier vs τ xs) (1::0::path) (ModuleBody.cfg r) false =
      .ok (.name label) := by
    rw [LabelAudit.identifier _ rfl]
    unfold LabelAudit.decode at read
    split at read <;> try contradiction
    rename_i allowed
    rw [ite_eq_left allowed]
    cases v : identifierStringValue (.production .LabelIdentifier vs τ xs) <;>
      rw [v] at read <;> cases read <;> rfl
  have parts : pieces r opts k [.terminal kw,.production .LabelIdentifier vs τ xs,.terminal semi]
      (0::path) (ModuleBody.cfg r) false = .ok [.word (spelling kw),.name label,.word (spelling semi)] := by
    unfold compile at id
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
      List.mapM_nil,Bool.false_and,Bool.and_false,Bool.false_and,Nat.reduceAdd,id]
    rcases kind with rfl|rfl <;> rfl
  rcases kind with rfl|rfl
  · refine ⟨{code := .break (some label)},[],?_,rfl,Exported.empty,rfl,by simp⟩
    rw [compile_wrapper (by decide)]
    conv =>
      lhs; whnf; arg 2
      change pieces r opts .BreakStatement [_,_,_] (0::path) (ModuleBody.cfg r) false
      rw [parts]
    rfl
  · refine ⟨{code := .continue (some label)},[],?_,rfl,Exported.empty,rfl,by simp⟩
    rw [compile_wrapper (by decide)]
    conv =>
      lhs; whnf; arg 2
      change pieces r opts .ContinueStatement [_,_,_] (0::path) (ModuleBody.cfg r) false
      rw [parts]
    rfl

end Ecma262.Runtime.ModuleCoverage.While
