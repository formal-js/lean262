module

public import Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions.Clauses.Lists

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions.Clauses
open Grammar Declarations ScriptSyntax SourceCode LoopAudit
open ExpressionCoverage (Within)
open StatementAudit (namesOnly compile_wrapper)
open StatementAudit.Blocks (Normal lex vars legacy result)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {src : Source} {n x y z : Node} {c : Config}
    {k : NT} {ts us vs ws kw lp rp colon sep semi : Grammar.Stream} {ρ σ τ υ : Env}
    {xs ys zs : List Node} {path : List Nat} {m : Mode} {ps : List ScriptBody} {b : ScriptBody}

open StatementAudit.Conditional (lowered one two compileOne compileTwo)
variable {ls es : Grammar.Stream} {α β : Env}

theorem simple (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production k us σ xs)) (supply : Operands.Supply r opts n)
    (kind : k ∈ StatementAudit.simpleKinds) :
    Code r opts m (.production .Statement ts ρ [.production k us σ xs]) := by
  intro path
  obtain ⟨_,atLeaf⟩ := pos
  have form := Branches.simple (Expressions.retained ok.parsed atLeaf) kind
  obtain ⟨act,run⟩ := Simple.action_with ok atLeaf form supply (0::path)
  refine ⟨StatementAudit.plain act,[],?_,?_,While.Exported.empty,rfl,.any ⟨rfl,rfl⟩,rfl⟩
  · rw [compile_wrapper (by decide)]
    exact run.compiled
  · cases form <;> rfl

theorem varStmt (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .VariableStatement us σ xs))
    (supply : Operands.Supply r opts n) :
    Code r opts m (.production .Statement ts ρ [.production .VariableStatement us σ xs]) := by
  intro path
  have site := Bindings.beginSite ok pos supply
  obtain ⟨_,_,_,_,_,rfl,word,_⟩ := StatementAudit.Bindings.var_shape (site.input ok).generated
  obtain ⟨items,code,scope⟩ := Blocks.entries ok (site.child (.tail _ (.head _))) (1::0::path)
  obtain ⟨ds,sc,correct⟩ := scope rfl
  have exp : While.Exported ds (variables true items).variables := by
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
  refine ⟨variables true items,ds,?_,?_,exp,exp.clean rfl rfl,.any ⟨rfl,rfl⟩,rfl⟩
  · rw [compile_wrapper (by decide)]
    exact (DeclarationAudit.compile_var word code).2
  · unfold namesOnly
    change (do return Scopes.same (← scopes _).normal.onlyVars : Declarations.Result) = _
    erw [sc]; rfl

theorem empty (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .Block vs τ [.terminal lp,.terminal rp])) :
    Code r opts m (.production .Statement ts ρ [.production .BlockStatement us σ
      [.production .Block vs τ [.terminal lp,.terminal rp]]]) := by
  intro path
  refine ⟨result (legacy r (ModuleBody.cfg r)) [],[],?_,rfl,While.Exported.empty,rfl,.any ⟨rfl,rfl⟩,rfl⟩
  rw [compile_wrapper (by decide)]
  exact StatementAudit.Blocks.enclose (Blocks.empty ok pos)

theorem jump (kind : (k = .BreakStatement ∧ m.blockBreak = false) ∨
    (k = .ContinueStatement ∧ m.blockContinue = false)) :
    Code r opts m (.production .Statement ts ρ
      [.production k us σ [.terminal kw,.terminal semi]]) := by
  intro path
  rcases kind with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact ⟨{code := .break none,freeBreak := true},[],rfl,rfl,While.Exported.empty,rfl,by simp [Flags,h],rfl⟩
  · exact ⟨{code := .continue none,freeContinue := true},[],rfl,rfl,While.Exported.empty,rfl,by simp [Flags,h],rfl⟩

theorem label (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .LabelIdentifier vs τ ys)) (mark : spelling colon = [58])
    (inner : Code r opts m (.production .Statement ls α xs)) :
    Code r opts m (.production .Statement ts ρ [.production .LabelledStatement us σ
      [.production .LabelIdentifier vs τ ys,.terminal colon,.production .LabelledItem ws υ
        [.production .Statement ls α xs]]]) := by
  intro path
  obtain ⟨label,decode⟩ := While.name ok pos
  obtain ⟨b,ds,done,sc,exp,_,flags⟩ := inner (0::2::0::path)
  let out := (LabelAudit.prepare .statement b).withLabel label
  refine ⟨out,ds,?_,?_,exp,rfl,flags⟩
  · rw [compile_wrapper (by decide)]
    have layout : LabelAudit.Layout .statement
        (.production .LabelledStatement us σ
          [.production .LabelIdentifier vs τ ys,.terminal colon,.production .LabelledItem ws υ
            [.production .Statement ls α xs]]) (.production .LabelIdentifier vs τ ys)
          (.production .Statement ls α xs) := .mk mark
    rw [layout.compile (answer := .ok b) (by exact done)]
    unfold LabelAudit.assemble
    rw [decode]
    rfl
  · unfold namesOnly at *
    change (do
      let s ← scopes (.production .Statement ls α xs)
      return ⟨s.normal.onlyVars,s.top.onlyVars⟩ : Declarations.Result) = _
    rw [sc]; rfl


theorem single (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .IfStatement us σ
      (one kw lp (.production .Expression es β ys) rp (.production .Statement ls α xs))))
    (supply : Operands.Supply r opts n) (inner : Code r opts m (.production .Statement ls α xs)) :
    Code r opts m (.production .Statement ts ρ [.production .IfStatement us σ
      (one kw lp (.production .Expression es β ys) rp (.production .Statement ls α xs))]) := by
  apply enrich (While.single ok pos supply inner.raw)
  intro path
  obtain ⟨b,_,done,_,_,_,good,_⟩ := inner (4::0::path)
  obtain ⟨e,test⟩ := Branches.guard ok (pos.child (.tail _ (.tail _ (.head _)))).position supply (2::0::path)
  refine ⟨b.nested (.ifThen e.code b.code),?_,good,rfl⟩
  rw [compile_wrapper (by decide)]
  exact compileOne (Branches.checked ok pos) test (Ecma262.Runtime.ModuleCoverage.While.arm done)

theorem double (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .IfStatement us σ
      (two kw lp (.production .Expression es β ys) rp (.production .Statement ls α xs) sep
        (.production .Statement vs τ zs))))
    (supply : Operands.Supply r opts n) (left : Code r opts m (.production .Statement ls α xs))
    (right : Code r opts m (.production .Statement vs τ zs)) :
    Code r opts m (.production .Statement ts ρ [.production .IfStatement us σ
      (two kw lp (.production .Expression es β ys) rp (.production .Statement ls α xs) sep
        (.production .Statement vs τ zs))]) := by
  apply enrich (While.double ok pos supply left.raw right.raw)
  intro path
  obtain ⟨a,_,leftCode,_,_,_,g,_⟩ := left (4::0::path)
  obtain ⟨b,_,rightCode,_,_,_,h,_⟩ := right (6::0::path)
  obtain ⟨e,test⟩ := Branches.guard ok (pos.child (.tail _ (.tail _ (.head _)))).position supply (2::0::path)
  refine ⟨(ScriptBody.list [a,b]).nested (.ifElse e.code a.code b.code),?_,?_⟩
  · rw [compile_wrapper (by decide)]
    exact compileTwo (Branches.checked ok pos) test (Ecma262.Runtime.ModuleCoverage.While.arm leftCode) (Ecma262.Runtime.ModuleCoverage.While.arm rightCode)
  · exact ⟨g.pair h,rfl⟩

/-- A named jump sets neither unlabelled flag. Its target is checked
separately by module acceptance. -/
theorem named (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .LabelIdentifier vs τ xs))
    (kind : k = .BreakStatement ∨ k = .ContinueStatement) :
    Code r opts m (.production .Statement ts ρ
      [.production k us σ [.terminal kw,.production .LabelIdentifier vs τ xs,.terminal semi]]) := by
  apply enrich (While.named_jump ok pos kind)
  intro path
  obtain ⟨label,read⟩ := While.name ok pos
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
  · refine ⟨{code := .break (some label)},?_,.any ⟨rfl,rfl⟩,rfl⟩
    rw [compile_wrapper (by decide)]
    conv =>
      lhs; whnf; arg 2
      change pieces r opts .BreakStatement [_,_,_] (0::path) (ModuleBody.cfg r) false
      rw [parts]
    rfl
  · refine ⟨{code := .continue (some label)},?_,.any ⟨rfl,rfl⟩,rfl⟩
    rw [compile_wrapper (by decide)]
    conv =>
      lhs; whnf; arg 2
      change pieces r opts .ContinueStatement [_,_,_] (0::path) (ModuleBody.cfg r) false
      rw [parts]
    rfl

theorem loopCode (ok : Accepted .module (sourceFeatures r opts) src n)
    (supply : Operands.Supply r opts n) (pos : Within n (.production k vs τ ys))
    (test : Mixed.loop k τ ys = true)
    (bodies : ∀ ls α ns, Node.production .Statement ls α ns ∈ ys →
      Code r opts iteration (.production .Statement ls α ns)) :
    Code r opts m (While.iterate ts ρ us σ ws υ (.production k vs τ ys)) := by
  have raw := fun ls α ns h => (bodies ls α ns h).raw
  apply enrich (Mixed.iteration ok supply pos test raw)
  intro path
  unfold While.iterate
  rw [compile_wrapper (by decide),compile_wrapper (by decide),compile_wrapper (by decide)]
  unfold Mixed.loop at test
  split at test
  · obtain ⟨b,_,done,_⟩ := raw _ _ _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (4::0::0::0::path)
    obtain ⟨e,t⟩ := Branches.guard ok (pos.child (.tail _ (.tail _ (.head _)))).position supply (2::0::0::0::path)
    exact ⟨_,StatementAudit.Bodies.compile_pre (.inl rfl) (Switch.checked ok pos) t done,.any ⟨rfl,rfl⟩,rfl⟩
  · obtain ⟨b,_,done,_⟩ := raw _ _ _ (.tail _ (.head _)) (1::0::0::0::path)
    obtain ⟨e,t⟩ := Branches.guard ok
      (pos.child (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).position supply (4::0::0::0::path)
    exact ⟨_,StatementAudit.Bodies.compile_post (Switch.checked ok pos) t done,.any ⟨rfl,rfl⟩,rfl⟩
  · obtain ⟨out,code,_,_,br,ct,no⟩ :=
      For.loop ok (For.origin ok pos (by simpa using test) (.inl rfl)) pos (.inl rfl) supply raw (0::0::0::path)
    exact ⟨out,code,.any ⟨br,ct⟩,no⟩
  · obtain ⟨out,code,_,_,br,ct,no⟩ :=
      For.loop ok (For.origin ok pos (by simpa using test) (.inr rfl)) pos (.inr rfl) supply raw (0::0::0::path)
    exact ⟨out,code,.any ⟨br,ct⟩,no⟩
  · contradiction

end Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions.Clauses
