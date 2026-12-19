module

public import Ecma262.Runtime.ModuleCoverage.Mixed.Lists

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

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


open While (Code)
open StatementAudit.Conditional (lowered one two compileOne compileTwo)
variable {ls es : Grammar.Stream} {α β : Env}

/-- Track free jumps outside iteration. Inside an iteration the loop
compiler consumes those flags, while block names still have to agree. -/
def AtItem (r : Realm) (opts : Options) (close : Bool) (x : Node) :=
  if close then Item r opts x else While.Item r opts x

def AtList (r : Realm) (opts : Options) (close : Bool) (x : Node) :=
  if close then Items r opts x else While.Items r opts x

theorem statementWhen (inner : Code r opts close (.production .Statement us σ ys)) :
    AtItem r opts close (.production .StatementListItem ts ρ [.production .Statement us σ ys]) := by
  cases close
  · exact While.statement_item inner
  · exact statement inner

theorem declarationWhen (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .LexicalDeclaration vs τ xs))
    (supply : Operands.Supply r opts n) :
    AtItem r opts close (.production .StatementListItem ts ρ [.production .Declaration us σ
      [.production .LexicalDeclaration vs τ xs]]) := by
  cases close
  · exact While.declaration_item ok pos supply
  · exact declaration ok pos supply

theorem firstWhen (inner : AtItem r opts close (.production .StatementListItem us σ ys)) :
    AtList r opts close (.production .StatementList ts ρ [.production .StatementListItem us σ ys]) := by
  cases close
  · exact While.first inner
  · exact first inner

theorem moreWhen (left : AtList r opts close (.production .StatementList us σ ys))
    (right : AtItem r opts close (.production .StatementListItem vs τ zs)) :
    AtList r opts close (.production .StatementList ts ρ
      [.production .StatementList us σ ys,.production .StatementListItem vs τ zs]) := by
  cases close
  · exact While.more left right
  · exact more left right

theorem blockWhen (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .Block vs τ [.terminal lp,.production .StatementList ws υ xs,.terminal rp]))
    (items : AtList r opts close (.production .StatementList ws υ xs)) :
    Code r opts close (.production .Statement ts ρ [.production .BlockStatement us σ
      [.production .Block vs τ [.terminal lp,.production .StatementList ws υ xs,.terminal rp]]]) := by
  cases close
  · exact While.block ok pos items
  · exact block ok pos items

theorem empty (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .Block vs τ [.terminal lp,.terminal rp])) :
    Code r opts close (.production .Statement ts ρ [.production .BlockStatement us σ
      [.production .Block vs τ [.terminal lp,.terminal rp]]]) := by
  intro path
  refine ⟨result (legacy r (ModuleBody.cfg r)) [],[],?_,rfl,While.Exported.empty,rfl,fun _ => ⟨rfl,rfl⟩⟩
  rw [compile_wrapper (by decide)]
  exact StatementAudit.Blocks.enclose (Blocks.empty ok pos)

theorem leaf (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production k us σ xs)) (supply : Operands.Supply r opts n)
    (kind : k ∈ StatementAudit.simpleKinds ∨ k = .VariableStatement) :
    Code r opts close (.production .Statement ts ρ [.production k us σ xs]) := by
  have raw : Code r opts false (.production .Statement ts ρ [.production k us σ xs]) := by
    rcases kind with simple|rfl
    · exact While.simple ok pos supply simple
    · exact While.varStmt ok pos supply
  cases close
  · exact raw
  · exact combine raw ((Branches.leaf ok pos supply kind).wrap (by decide))

theorem single (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .IfStatement us σ
      (one kw lp (.production .Expression es β ys) rp (.production .Statement ls α xs))))
    (supply : Operands.Supply r opts n) (inner : Code r opts close (.production .Statement ls α xs)) :
    Code r opts close (.production .Statement ts ρ [.production .IfStatement us σ
      (one kw lp (.production .Expression es β ys) rp (.production .Statement ls α xs))]) := by
  cases close
  · exact While.single ok pos supply inner
  apply combine (While.single ok pos supply (forget inner))
  intro path
  obtain ⟨b,_,done,_,_,_,good⟩ := inner (4::0::path)
  obtain ⟨e,test⟩ := Branches.guard ok (pos.child (.tail _ (.tail _ (.head _)))).position supply (2::0::path)
  refine ⟨b.nested (.ifThen e.code b.code),?_,good rfl⟩
  change compile _ _ _ _ _ false = _
  rw [compile_wrapper (by decide)]
  exact compileOne (Branches.checked ok pos) test (Ecma262.Runtime.ModuleCoverage.While.arm done)

theorem double (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .IfStatement us σ
      (two kw lp (.production .Expression es β ys) rp (.production .Statement ls α xs) sep
        (.production .Statement vs τ zs))))
    (supply : Operands.Supply r opts n) (left : Code r opts close (.production .Statement ls α xs))
    (right : Code r opts close (.production .Statement vs τ zs)) :
    Code r opts close (.production .Statement ts ρ [.production .IfStatement us σ
      (two kw lp (.production .Expression es β ys) rp (.production .Statement ls α xs) sep
        (.production .Statement vs τ zs))]) := by
  cases close
  · exact While.double ok pos supply left right
  apply combine (While.double ok pos supply (forget left) (forget right))
  intro path
  obtain ⟨a,_,leftCode,_,_,_,g⟩ := left (4::0::path)
  obtain ⟨b,_,rightCode,_,_,_,h⟩ := right (6::0::path)
  obtain ⟨e,test⟩ := Branches.guard ok (pos.child (.tail _ (.tail _ (.head _)))).position supply (2::0::path)
  refine ⟨(ScriptBody.list [a,b]).nested (.ifElse e.code a.code b.code),?_,?_⟩
  · change compile _ _ _ _ _ false = _
    rw [compile_wrapper (by decide)]
    exact compileTwo (Branches.checked ok pos) test (Ecma262.Runtime.ModuleCoverage.While.arm leftCode) (Ecma262.Runtime.ModuleCoverage.While.arm rightCode)
  · obtain ⟨br,ct⟩ := g rfl
    obtain ⟨br',ct'⟩ := h rfl
    simp [Good,ScriptBody.nested,ScriptBody.list,br,ct,br',ct']


/-- A named jump sets neither unlabelled flag. Its target is checked
separately by module acceptance. -/
theorem named (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .LabelIdentifier vs τ xs))
    (kind : k = .BreakStatement ∨ k = .ContinueStatement) :
    Code r opts close (.production .Statement ts ρ
      [.production k us σ [.terminal kw,.production .LabelIdentifier vs τ xs,.terminal semi]]) := by
  cases close
  · exact While.named_jump ok pos kind
  apply combine (While.named_jump ok pos kind)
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
  · refine ⟨{code := .break (some label)},?_,rfl,rfl⟩
    change compile _ _ _ _ _ false = _
    rw [compile_wrapper (by decide)]
    conv =>
      lhs; whnf; arg 2
      change pieces r opts .BreakStatement [_,_,_] (0::path) (ModuleBody.cfg r) false
      rw [parts]
    rfl
  · refine ⟨{code := .continue (some label)},?_,rfl,rfl⟩
    change compile _ _ _ _ _ false = _
    rw [compile_wrapper (by decide)]
    conv =>
      lhs; whnf; arg 2
      change pieces r opts .ContinueStatement [_,_,_] (0::path) (ModuleBody.cfg r) false
      rw [parts]
    rfl

end Ecma262.Runtime.ModuleCoverage.Mixed
