module

public import Ecma262.Runtime.ModuleCoverage.While

@[expose] public section

/-! Mixed ordinary statements at strict module scope. The block proof
tracks jump flags in addition to declaration order. An unlabelled jump
cannot cross the outer boundary of a module item. -/
namespace Ecma262.Runtime.ModuleCoverage.Mixed
open Grammar Declarations ScriptSyntax SourceCode LoopAudit
open ExpressionCoverage (Within)
open StatementAudit (namesOnly compile_wrapper)
open StatementAudit.Blocks (Normal lex vars legacy result)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {src : Source} {n x y z : Node} {c : Config}
    {k : NT} {ts us vs ws kw lp rp colon sep semi : Grammar.Stream} {ρ σ τ υ : Env}
    {xs ys zs : List Node} {path : List Nat} {close : Bool} {ps : List ScriptBody} {b : ScriptBody}


open StatementAudit.Blocks (Closed)
open While (Code)

theorem forget (h : Code r opts true x) : Code r opts false x := by
  intro path
  obtain ⟨b,ds,run,sc,exp,blank,_⟩ := h path
  exact ⟨b,ds,run,sc,exp,blank,by simp⟩

theorem combine (facts : Code r opts false x) (body : Bindings.Body r opts x) :
    Code r opts true x := by
  intro path
  obtain ⟨b,ds,run,sc,exp,blank,_⟩ := facts path
  obtain ⟨b',done,good⟩ := body path
  change compile r opts x path (ModuleBody.cfg r) false = _ at done
  cases run.symm.trans done
  exact ⟨b,ds,run,sc,exp,blank,fun _ => good⟩

def Item (r : Realm) (opts : Options) (x : Node) : Prop :=
  ∀ path, ∃ b, compile r opts x path (ModuleBody.cfg r) false = .ok (.body b) ∧
    Normal x [b] ∧ Good b

def Items (r : Realm) (opts : Options) (x : Node) : Prop :=
  ∀ path, ∃ ps, compile r opts x path (ModuleBody.cfg r) false = .ok (.items ps) ∧
    Normal x ps ∧ Closed ps

theorem Item.opened (h : Item r opts x) : While.Item r opts x := by
  intro path
  obtain ⟨b,run,sc,_⟩ := h path
  exact ⟨b,run,sc⟩

theorem Items.opened (h : Items r opts x) : While.Items r opts x := by
  intro path
  obtain ⟨ps,run,sc,_⟩ := h path
  exact ⟨ps,run,sc⟩

theorem statement (inner : Code r opts true (.production .Statement us σ ys)) :
    Item r opts (.production .StatementListItem ts ρ [.production .Statement us σ ys]) := by
  intro path
  obtain ⟨b,run,sc⟩ := While.statement_item (ts := ts) (ρ := ρ) (forget inner) path
  obtain ⟨_,_,done,_,_,_,good⟩ := inner (0::path)
  have eq := run
  rw [compile_wrapper (by decide)] at eq
  cases eq.symm.trans done
  exact ⟨b,run,sc,good rfl⟩

theorem declaration (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .LexicalDeclaration vs τ xs))
    (supply : Operands.Supply r opts n) :
    Item r opts (.production .StatementListItem ts ρ [.production .Declaration us σ
      [.production .LexicalDeclaration vs τ xs]]) := by
  intro path
  obtain ⟨kind,items,bound,done⟩ := Bindings.lexical ok (Bindings.beginSite ok pos supply) (0::0::path)
  refine ⟨DeclarationAudit.lexicalBody true kind items,?_,StatementAudit.Blocks.lexical_normal bound,rfl,rfl⟩
  rw [compile_wrapper (by decide),compile_wrapper (by decide)]
  exact done

theorem first (inner : Item r opts (.production .StatementListItem us σ ys)) :
    Items r opts (.production .StatementList ts ρ [.production .StatementListItem us σ ys]) := by
  intro path
  obtain ⟨b,done,normal,good⟩ := inner (0::path)
  refine ⟨[b],?_,normal,by simpa [Closed,Good] using good⟩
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

theorem more (left : Items r opts (.production .StatementList us σ ys))
    (right : Item r opts (.production .StatementListItem vs τ zs)) :
    Items r opts (.production .StatementList ts ρ
      [.production .StatementList us σ ys,.production .StatementListItem vs τ zs]) := by
  intro path
  obtain ⟨ps,a,normal,closed⟩ := left (0::path)
  obtain ⟨b,h,last,good⟩ := right (1::path)
  obtain ⟨_,run,names⟩ := While.more (ts := ts) (ρ := ρ) left.opened right.opened path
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
  intro d m
  rcases List.mem_append.mp m with p|q
  · exact closed d p
  · cases List.mem_singleton.mp q
    exact good

theorem block (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .Block vs τ [.terminal lp,.production .StatementList ws υ xs,.terminal rp]))
    (items : Items r opts (.production .StatementList ws υ xs)) :
    Code r opts true (.production .Statement ts ρ [.production .BlockStatement us σ
      [.production .Block vs τ [.terminal lp,.production .StatementList ws υ xs,.terminal rp]]]) := by
  apply combine (While.block ok pos items.opened)
  intro path
  obtain ⟨ps,done,⟨l,el,ll,vl⟩,closed⟩ := items (1::0::0::path)
  have norm : Normal (.production .Block vs τ
      [.terminal lp,.production .StatementList ws υ xs,.terminal rp]) ps := by
    refine ⟨.same l.normal,?_,ll,vl⟩
    change (do return Scopes.same (← scopes _).normal : Declarations.Result) = _
    rw [el]; rfl
  refine ⟨result (legacy r (ModuleBody.cfg r)) ps,?_,closed.flags⟩
  change compile _ _ _ _ _ false = _
  rw [compile_wrapper (by decide)]
  exact StatementAudit.Blocks.enclose (Blocks.body ok pos norm done)

end Ecma262.Runtime.ModuleCoverage.Mixed
