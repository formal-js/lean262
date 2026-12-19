module

public import Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions.Clauses.Context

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

open DeclarationAudit (Entries names Head disposing lexicalBody)
variable {kind : Declarations.Kind} {items : BindingList}

theorem declaration (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .LexicalDeclaration vs τ xs))
    (supply : Operands.Supply r opts n) :
    Item r opts m (.production .StatementListItem ts ρ [.production .Declaration us σ
      [.production .LexicalDeclaration vs τ xs]]) := by
  intro path
  by_cases clear : StatementErrors.containsUsing (.production .LexicalDeclaration vs τ xs) = false
  · have site := Bindings.beginSite ok pos supply
    obtain ⟨_,found⟩ := pos
    have valid : StatementErrors.checkLexical (.production .LexicalDeclaration vs τ xs) = .ok () :=
      (AnnexC.module_at ok found).statement
    obtain ⟨kind,_,_,_,_,_,rfl,normal,shape,_⟩ :=
      StatementAudit.Bindings.lexical_shape (site.input ok).generated clear
    obtain ⟨items,parts⟩ := Bindings.entries (v := false) ok (site.child (.tail _ (.head _))) (1::0::0::path)
    obtain ⟨bound,run⟩ := Ecma262.Runtime.ModuleCoverage.Bindings.regular shape normal parts valid
    refine ⟨lexicalBody true kind items,?_,StatementAudit.Blocks.lexical_normal bound,
      .any ⟨rfl,rfl⟩,fun _ => normal⟩
    rw [compile_wrapper (by decide),compile_wrapper (by decide)]
    exact run
  · obtain ⟨kind,items,bound,done⟩ := Bindings.lexical ok (Bindings.beginSite ok pos supply) (0::0::path)
    refine ⟨lexicalBody true kind items,?_,StatementAudit.Blocks.lexical_normal bound,
      .any ⟨rfl,rfl⟩,?_⟩
    · rw [compile_wrapper (by decide),compile_wrapper (by decide)]
      exact done
    · intro h
      change ((StatementErrors.containsUsing (.production .LexicalDeclaration vs τ xs) || false) || false) = false at h
      exact (clear (by simpa only [Bool.or_false] using h)).elim

theorem statement (inner : Code r opts m (.production .Statement us σ ys)) :
    Item r opts m (.production .StatementListItem ts ρ [.production .Statement us σ ys]) := by
  intro path
  obtain ⟨b,run,sc⟩ := While.statement_item (ts := ts) (ρ := ρ) inner.raw path
  obtain ⟨_,_,done,_,_,_,good,clean⟩ := inner (0::path)
  have eq := run
  rw [compile_wrapper (by decide)] at eq
  cases eq.symm.trans done
  exact ⟨b,run,sc,good,fun _ => clean⟩

theorem first (inner : Item r opts m (.production .StatementListItem us σ ys)) :
    Items r opts m (.production .StatementList ts ρ [.production .StatementListItem us σ ys]) := by
  intro path
  obtain ⟨b,done,normal,good,no⟩ := inner (0::path)
  refine ⟨[b],?_,normal,good.one,?clean⟩
  case clean =>
    intro h
    change (StatementErrors.containsUsing _ || false) = false at h
    have e := no (by simpa only [Bool.or_false] using h)
    simpa [ScriptBody.list] using e
  have parts : pieces r opts .StatementList [.production .StatementListItem us σ ys]
      path (ModuleBody.cfg r) false = .ok [.body b] := by
    unfold compile at done
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
      List.mapM_nil,Bool.false_and,Bool.and_false,Bool.false_and,done]
    rfl
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
    change pieces r opts .StatementList [_] path (ModuleBody.cfg r) false
    rw [parts]
  rfl

theorem more (left : Items r opts m (.production .StatementList us σ ys))
    (right : Item r opts m (.production .StatementListItem vs τ zs)) :
    Items r opts m (.production .StatementList ts ρ
      [.production .StatementList us σ ys,.production .StatementListItem vs τ zs]) := by
  intro path
  obtain ⟨ps,a,normal,closed,prior⟩ := left (0::path)
  obtain ⟨b,h,last,good,after⟩ := right (1::path)
  obtain ⟨_,run,names⟩ := While.more (ts := ts) (ρ := ρ) left.raw right.raw path
  have parts : pieces r opts .StatementList
      [.production .StatementList us σ ys,.production .StatementListItem vs τ zs]
      path (ModuleBody.cfg r) false = .ok [.items ps,.body b] := by
    unfold compile at a h
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
      List.mapM_nil,Bool.false_and,Bool.and_false,Bool.false_and,Nat.reduceAdd,a,h]
    rfl
  refine ⟨_,run,names,?_⟩
  conv at run =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
    change pieces r opts .StatementList [_,_] path (ModuleBody.cfg r) false
    rw [parts]
  change (Except.ok (.items (ps ++ [b])) : Syntax.Translation Piece) = _ at run
  cases run
  refine ⟨closed.append good.one,?_⟩
  intro clear
  change (StatementErrors.containsUsing (.production .StatementList us σ ys) ||
    (StatementErrors.containsUsing (.production .StatementListItem vs τ zs) || false)) = false at clear
  simp only [Bool.or_false,Bool.or_eq_false_iff] at clear
  have p := prior clear.1
  have q := after clear.2
  change ps.any ScriptBody.usingDecl = false at p
  change (ps ++ [b]).any ScriptBody.usingDecl = false
  rw [List.any_append,p];simp [q]

theorem block (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .Block vs τ [.terminal lp,.production .StatementList ws υ xs,.terminal rp]))
    (items : Items r opts m (.production .StatementList ws υ xs)) :
    Code r opts m (.production .Statement ts ρ [.production .BlockStatement us σ
      [.production .Block vs τ [.terminal lp,.production .StatementList ws υ xs,.terminal rp]]]) := by
  apply enrich (While.block ok pos items.raw)
  intro path
  obtain ⟨ps,done,⟨l,el,ll,vl⟩,closed,_⟩ := items (1::0::0::path)
  have norm : Normal (.production .Block vs τ
      [.terminal lp,.production .StatementList ws υ xs,.terminal rp]) ps := by
    refine ⟨.same l.normal,?_,ll,vl⟩
    change (do return Scopes.same (← scopes _).normal : Declarations.Result) = _
    rw [el]; rfl
  refine ⟨result (legacy r (ModuleBody.cfg r)) ps,?_,closed,rfl⟩
  rw [compile_wrapper (by decide)]
  exact StatementAudit.Blocks.enclose (Blocks.body ok pos norm done)

end Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions.Clauses
