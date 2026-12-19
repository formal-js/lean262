module

public import Ecma262.Runtime.ModuleCoverage.While.Leaves

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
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


open StatementAudit.Bodies (compile_pre compile_post)
open StatementAudit.Conditional (lowered compileOne compileTwo one two)

private theorem checked (ok : Accepted .module (sourceFeatures r opts) src n) (pos : Within n x) :
    accepted r opts (ModuleBody.cfg r) x = .ok () := by
  obtain ⟨_,found⟩ := pos
  simpa [accepted,ModuleBody.cfg,Entry.config,Entry.goal,sourceFeatures]
    using (AnnexC.module_at ok found).statement

def iterate (ts : Grammar.Stream) (ρ : Env) (us : Grammar.Stream) (σ : Env)
    (ws : Grammar.Stream) (υ : Env) (x : Node) :=
  Node.production .Statement ts ρ [.production .BreakableStatement us σ
    [.production .IterationStatement ws υ [x]]]

private theorem close_loop (kind : k = .WhileStatement ∨ k = .DoWhileStatement)
    (code : ∀ path, ∃ b ds, compile r opts (.production k vs τ zs) path (ModuleBody.cfg r) false =
        .ok (.body b) ∧ namesOnly (.production k vs τ zs) ds ∧ Exported ds b.variables ∧
        blockDecls b = [] ∧ Good b) :
    Code r opts close (iterate ts ρ us σ ws υ (.production k vs τ zs)) := by
  intro path
  obtain ⟨out,ds,run,sc,exp,nolex,good⟩ := code (0::0::0::path)
  refine ⟨out,ds,?_,?_,exp,nolex,fun _ => good⟩
  · unfold iterate
    rw [compile_wrapper (by decide),compile_wrapper (by decide),compile_wrapper (by decide)]
    exact run
  · unfold namesOnly at *
    rcases kind with rfl|rfl
    all_goals
      change (do return Scopes.same (← scopes _).normal.onlyVars : Declarations.Result) = _
      erw [sc]; rfl

variable {ls es : Grammar.Stream} {α β : Env}

theorem pre (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .WhileStatement vs τ
      [.terminal kw,.terminal lp,.production .Expression es β ys,.terminal rp,
        .production .Statement ls α xs]))
    (supply : Operands.Supply r opts n) (inner : Code r opts false (.production .Statement ls α xs)) :
    Code r opts close (iterate ts ρ us σ ws υ (.production .WhileStatement vs τ
      [.terminal kw,.terminal lp,.production .Expression es β ys,.terminal rp,
        .production .Statement ls α xs])) := by
  apply close_loop (.inl rfl)
  intro path
  obtain ⟨b,ds,done,sc,exp,_⟩ := inner (4::path)
  obtain ⟨e,test⟩ := Branches.guard ok (pos.child (.tail _ (.tail _ (.head _)))).position supply (2::path)
  let out := StatementAudit.Bodies.lowered .WhileStatement e b
  refine ⟨out,ds,compile_pre (.inl rfl) (checked ok pos) test done,?_,exp,
    Exported.clean (b := out) exp rfl rfl,rfl,rfl⟩
  unfold namesOnly at *
  change (do return Scopes.same {variables := (← scopes _).normal.variables} : Declarations.Result) = _
  rw [sc]; rfl

theorem post (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .DoWhileStatement vs τ
      [.terminal kw,.production .Statement ls α xs,.terminal sep,.terminal lp,
        .production .Expression es β ys,.terminal rp,.terminal semi]))
    (supply : Operands.Supply r opts n) (inner : Code r opts false (.production .Statement ls α xs)) :
    Code r opts close (iterate ts ρ us σ ws υ (.production .DoWhileStatement vs τ
      [.terminal kw,.production .Statement ls α xs,.terminal sep,.terminal lp,
        .production .Expression es β ys,.terminal rp,.terminal semi])) := by
  apply close_loop (.inr rfl)
  intro path
  obtain ⟨b,ds,done,sc,exp,_⟩ := inner (1::path)
  obtain ⟨e,test⟩ := Branches.guard ok
    (pos.child (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).position supply (4::path)
  let out := StatementAudit.Bodies.lowered .DoWhileStatement e b
  refine ⟨out,ds,compile_post (checked ok pos) test done,?_,exp,
    Exported.clean (b := out) exp rfl rfl,rfl,rfl⟩
  unfold namesOnly at *
  change (do return Scopes.same {variables := (← scopes _).normal.variables} : Declarations.Result) = _
  rw [sc]; rfl

theorem label (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .LabelIdentifier vs τ ys)) (mark : spelling colon = [58])
    (inner : Code r opts close (.production .Statement ls α xs)) :
    Code r opts close (.production .Statement ts ρ [.production .LabelledStatement us σ
      [.production .LabelIdentifier vs τ ys,.terminal colon,.production .LabelledItem ws υ
        [.production .Statement ls α xs]]]) := by
  intro path
  obtain ⟨label,decode⟩ := name ok pos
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


theorem arm (done : compile r opts (.production .Statement ls α xs) path
    (ModuleBody.cfg r) false = .ok (.body b)) :
    lowered r opts (ModuleBody.cfg r) (.production .Statement ls α xs) path = .ok (.body b) := by
  rw [lowered,done]; rfl

private def fromStatement (x : Node) : Declarations.Result := do
  return .same { variables := (← scopes x).normal.variables }

private def combine (x y : Node) : Declarations.Result := do
  return (← fromStatement x).append (← fromStatement y)

theorem single (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .IfStatement us σ
      (one kw lp (.production .Expression es β ys) rp (.production .Statement ls α xs))))
    (supply : Operands.Supply r opts n) (inner : Code r opts false (.production .Statement ls α xs)) :
    Code r opts false (.production .Statement ts ρ [.production .IfStatement us σ
      (one kw lp (.production .Expression es β ys) rp (.production .Statement ls α xs))]) := by
  intro path
  obtain ⟨b,ds,done,sc,exp,_⟩ := inner (4::0::path)
  obtain ⟨e,test⟩ := Branches.guard ok (pos.child (.tail _ (.tail _ (.head _)))).position supply (2::0::path)
  let out := b.nested (.ifThen e.code b.code)
  refine ⟨out,ds,?_,?_,exp,Exported.clean (b := out) exp rfl rfl,by simp⟩
  · rw [compile_wrapper (by decide)]
    exact compileOne (checked ok pos) test (arm done)
  · unfold namesOnly at *
    change (do return Scopes.same (← fromStatement (.production .Statement ls α xs)).normal.onlyVars :
      Declarations.Result) = _
    unfold fromStatement
    rw [sc]; rfl

theorem double (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .IfStatement us σ
      (two kw lp (.production .Expression es β ys) rp (.production .Statement ls α xs) sep
        (.production .Statement vs τ zs))))
    (supply : Operands.Supply r opts n) (left : Code r opts false (.production .Statement ls α xs))
    (right : Code r opts false (.production .Statement vs τ zs)) :
    Code r opts false (.production .Statement ts ρ [.production .IfStatement us σ
      (two kw lp (.production .Expression es β ys) rp (.production .Statement ls α xs) sep
        (.production .Statement vs τ zs))]) := by
  intro path
  obtain ⟨a,ls',leftCode,sl,el,_⟩ := left (4::0::path)
  obtain ⟨b,rs',rightCode,sr,er,_⟩ := right (6::0::path)
  obtain ⟨e,test⟩ := Branches.guard ok (pos.child (.tail _ (.tail _ (.head _)))).position supply (2::0::path)
  let out := (ScriptBody.list [a,b]).nested (.ifElse e.code a.code b.code)
  have exp : Exported (ls' ++ rs') out.variables := by
    have eq : out.variables = a.variables ++ b.variables := by simp [out,ScriptBody.nested,ScriptBody.list]
    rw [eq]
    exact el.append er
  refine ⟨out,ls' ++ rs',?_,?_,exp,exp.clean rfl rfl,by simp⟩
  · rw [compile_wrapper (by decide)]
    exact compileTwo (checked ok pos) test (arm leftCode) (arm rightCode)
  · unfold namesOnly at *
    change (do return Scopes.same (← combine (.production .Statement ls α xs)
      (.production .Statement vs τ zs)).normal.onlyVars : Declarations.Result) = _
    unfold combine fromStatement
    rw [sl,sr]; rfl

end Ecma262.Runtime.ModuleCoverage.While
