module

public import Ecma262.Runtime.ModuleCoverage.Blocks
public import Ecma262.Runtime.ModuleCoverage.Branches
public import Ecma262.Runtime.StatementAudit.BodyCompiler
public import Ecma262.Runtime.LabelAudit.Compiler

@[expose] public section

/-! An ordinary statement inside a module loop may contribute var bindings
and may have open jumps. Its lexical declarations stay inside their block.
At the outer loop both free jump flags must be clear. -/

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


def Exported (ds : List Node) (vs : List IR.VarDecl) : Prop :=
  (∀ d ∈ vs, ∃ ns, d = .binding ns) ∧ namesOf ds = .ok (vs.flatMap IR.VarDecl.names)

def Code (r : Realm) (opts : Options) (close : Bool) (x : Node) : Prop :=
  ∀ path, ∃ b ds, compile r opts x path (ModuleBody.cfg r) false = .ok (.body b) ∧
    namesOnly x ds ∧ Exported ds b.variables ∧ blockDecls b = [] ∧ (close → Good b)

def Item (r : Realm) (opts : Options) (x : Node) : Prop :=
  ∀ path, ∃ b, compile r opts x path (ModuleBody.cfg r) false = .ok (.body b) ∧ Normal x [b]

def Items (r : Realm) (opts : Options) (x : Node) : Prop :=
  ∀ path, ∃ ps, compile r opts x path (ModuleBody.cfg r) false = .ok (.items ps) ∧ Normal x ps

theorem Code.closed (h : Code r opts true x) : Bindings.Body r opts x := by
  intro path
  obtain ⟨b,_,done,_,_,_,good⟩ := h path
  exact ⟨b,done,good rfl⟩

theorem Exported.empty : Exported [] [] := ⟨by simp,rfl⟩

theorem Exported.append {a b : List IR.VarDecl} (p : Exported xs a) (q : Exported ys b) :
    Exported (xs ++ ys) (a ++ b) := by
  refine ⟨?_,by rw [List.flatMap_append]; exact StatementAudit.names_append p.2 q.2⟩
  intro d m
  rcases List.mem_append.mp m with h|h
  · exact p.1 d h
  · exact q.1 d h

theorem Exported.clean (p : Exported xs b.variables) (noLex : b.lexical = [])
    (scope : b.blockScope = none) : blockDecls b = [] := by
  simp [blockDecls,scope,noLex,blockFunctions,List.filterMap_eq_nil_iff]
  intro d h
  obtain ⟨ns,rfl⟩ := p.1 d h
  rfl

theorem Exported.same (p : Exported xs b.variables) : blockVars b = b.variables := by
  apply List.filter_eq_self.mpr
  intro d h
  obtain ⟨ns,rfl⟩ := p.1 d h
  rfl

theorem from_filter {s : ScriptBody} (h : namesOf xs = .ok ((blockVars s).flatMap IR.VarDecl.names)) :
    Exported xs (blockVars s) := by
  refine ⟨?_,h⟩
  intro d m
  have hit := (List.mem_filter.mp m).2
  cases d with
  | binding ns => exact ⟨ns,rfl⟩
  | function => contradiction

theorem statement_item (inner : Code r opts false (.production .Statement us σ ys)) :
    Item r opts (.production .StatementListItem ts ρ [.production .Statement us σ ys]) := by
  intro path
  obtain ⟨b,ds,done,sc,exp,no,_⟩ := inner (0::path)
  refine ⟨b,(compile_wrapper (by decide) _ _ _ _ _ _ _ _).trans done,
    .same {variables := ds},sc,?_,?_⟩
  · have scope : blockDecls (ScriptBody.list [b]) = [] := by
      change [b].flatMap blockDecls = []
      simp [no]
    rw [lex,blockNames,scope]
    rfl
  · change namesOf ds = _
    have eq : (ScriptBody.list [b]).variables = b.variables := by simp [ScriptBody.list]
    simp only [vars,blockVars,eq]
    exact (show namesOf ds = .ok ((blockVars b).flatMap IR.VarDecl.names) by
      rw [exp.same]; exact exp.2)

theorem declaration_item (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .LexicalDeclaration vs τ xs))
    (supply : Operands.Supply r opts n) :
    Item r opts (.production .StatementListItem ts ρ [.production .Declaration us σ
      [.production .LexicalDeclaration vs τ xs]]) := by
  intro path
  obtain ⟨kind,items,bound,done⟩ := Bindings.lexical ok (Bindings.beginSite ok pos supply) (0::0::path)
  refine ⟨DeclarationAudit.lexicalBody true kind items,?_,StatementAudit.Blocks.lexical_normal bound⟩
  rw [compile_wrapper (by decide),compile_wrapper (by decide)]
  exact done


theorem first (inner : Item r opts (.production .StatementListItem us σ ys)) :
    Items r opts (.production .StatementList ts ρ [.production .StatementListItem us σ ys]) := by
  intro path
  obtain ⟨b,done,normal⟩ := inner (0::path)
  refine ⟨[b],?_,normal⟩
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
  obtain ⟨ps,a,l,el,ll,vl⟩ := left (0::path)
  obtain ⟨b,h,d,ed,ld,vd⟩ := right (1::path)
  refine ⟨ps ++ [b],?_,l.append d,?_,?_,?_⟩
  · have parts : pieces r opts .StatementList
        [.production .StatementList us σ ys,.production .StatementListItem vs τ zs]
        path (ModuleBody.cfg r) false = .ok [.items ps,.body b] := by
      unfold compile at a h
      simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
        List.mapM_nil,Bool.false_and,Bool.and_false,Bool.false_and,Nat.reduceAdd,a,h]
      rfl
    conv =>
      lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
      change pieces r opts .StatementList [_,_] path (ModuleBody.cfg r) false
      rw [parts]
    rfl
  · change (do return (← scopes _).append (← scopes _) : Declarations.Result) = _
    rw [el,ed]; rfl
  · rw [StatementAudit.Blocks.lex_append]
    exact StatementAudit.names_append ll ld
  · rw [StatementAudit.Blocks.vars_append]
    exact StatementAudit.names_append vl vd

theorem block (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .Block vs τ [.terminal lp,.production .StatementList ws υ xs,.terminal rp]))
    (items : Items r opts (.production .StatementList ws υ xs)) :
    Code r opts false (.production .Statement ts ρ [.production .BlockStatement us σ
      [.production .Block vs τ [.terminal lp,.production .StatementList ws υ xs,.terminal rp]]]) := by
  intro path
  obtain ⟨ps,done,l,el,ll,vl⟩ := items (1::0::0::path)
  have norm : Normal (.production .Block vs τ
      [.terminal lp,.production .StatementList ws υ xs,.terminal rp]) ps := by
    refine ⟨.same l.normal,?_,ll,vl⟩
    change (do return Scopes.same (← scopes _).normal : Declarations.Result) = _
    rw [el]; rfl
  let out := result (legacy r (ModuleBody.cfg r)) ps
  have exp : Exported l.normal.variables out.variables := from_filter (s := ScriptBody.list ps) vl
  refine ⟨out,l.normal.variables,?_,?_,exp,exp.clean rfl rfl,by simp⟩
  · rw [compile_wrapper (by decide)]
    exact StatementAudit.Blocks.enclose (Blocks.body ok pos norm done)
  · unfold namesOnly
    change (do
      return Scopes.same (← scopes (.production .Block vs τ
        [.terminal lp,.production .StatementList ws υ xs,.terminal rp])).normal.onlyVars :
      Declarations.Result) = _
    have inner : scopes (.production .Block vs τ
        [.terminal lp,.production .StatementList ws υ xs,.terminal rp]) = .ok (.same l.normal) := by
      change (do return Scopes.same (← scopes _).normal : Declarations.Result) = _
      rw [el]; rfl
    rw [inner]; rfl

end Ecma262.Runtime.ModuleCoverage.While
