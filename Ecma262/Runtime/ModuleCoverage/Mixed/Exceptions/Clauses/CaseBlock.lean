module

public import Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions.Clauses.Cases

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
    {xs ys zs : List Node} {path : List Nat} {m : Mode} {ps : List Piece}

open StatementAudit.Switch (Inputs allParts web)
open Switch (checked)

/-- The lexical check applies to one concatenation, in source order,
including the default body exactly where it occurred. -/
theorem sharedScope {legacy : Bool} (valid : Grammar.LegacyFunctions.validBlock x legacy = .ok true)
    (names : Agrees m (Declarations.scopes x) (allParts a d b)) :
    ∃ cases, switchBlock legacy a d b =
      .ok (.caseBlock (ScriptBody.list (allParts a d b)) cases) := by
  let ps := allParts a d b
  have no : (ScriptBody.list ps).usingDecl = false := names.flags.2
  have guard : legacy = true ∨
      (!decide (StatementAudit.Blocks.lex ps).Nodup || (StatementAudit.Blocks.lex ps).any (StatementAudit.Blocks.vars ps).contains) = false := by
    cases legacy with
    | true => exact .inl rfl
    | false =>
      right
      obtain ⟨⟨sc,scope,l,v⟩,_⟩ := names
      have lx : lexicallyDeclaredNames x = .ok (StatementAudit.Blocks.lex ps) := by
        unfold lexicallyDeclaredNames; rw [scope];exact l
      have vx : varDeclaredNames x = .ok (StatementAudit.Blocks.vars ps) := by
        unfold varDeclaredNames; rw [scope];exact v
      simp only [Grammar.LegacyFunctions.validBlock,lx,vx,Bind.bind,Except.bind] at valid
      split at valid
      · cases valid
      rename_i clear
      split at valid
      · rename_i distinct
        simp [distinct,clear]
      · cases valid
  unfold ps allParts at no guard
  dsimp only [switchBlock]
  rw [no]
  rcases guard with rfl|good
  · exact ⟨_,checkBlock_legacy _ .CaseBlock _⟩
  · unfold checkBlock
    unfold StatementAudit.Blocks.lex StatementAudit.Blocks.vars at good
    simp only [Bool.false_eq_true,ite_false,good]
    cases legacy <;> exact ⟨_,rfl⟩

private theorem caseCompiled (valid : accepted r opts (ModuleBody.cfg r) (.production .CaseBlock ts ρ xs) = .ok ())
    (input : Inputs r opts (ModuleBody.cfg r) path 0 xs ps) :
    compile r opts (.production .CaseBlock ts ρ xs) path (ModuleBody.cfg r) false =
      switchPart (web r (ModuleBody.cfg r)) .CaseBlock ps := by
  have pass := Ecma262.Runtime.ModuleCoverage.Switch.caseValid valid
  unfold accepted at valid
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [valid]; whnf; arg 2
    change pieces r opts _ xs path (ModuleBody.cfg r) false
    rw [input.compiled _ rfl]
  change checkBlockNode (.production .CaseBlock ts ρ xs) (web r (ModuleBody.cfg r))
    (switchPart (web r (ModuleBody.cfg r)) .CaseBlock ps) = _
  unfold checkBlockNode
  rw [pass]


def Built (r : Realm) (opts : Options) (m : Mode) (path : List Nat) (node : Node) :=
  ∃ ps cases, compile r opts node path (ModuleBody.cfg r) false =
    .ok (.caseBlock (ScriptBody.list ps) cases) ∧ Agrees m (scopes node) ps

private theorem join (valid : accepted r opts (ModuleBody.cfg r) (.production .CaseBlock ts ρ xs) = .ok ())
    (input : Inputs r opts (ModuleBody.cfg r) path 0 xs ps)
    (a : Cases) (d : Option ScriptBody) (b : Cases)
    (step : switchPart (web r (ModuleBody.cfg r)) .CaseBlock ps = switchBlock (web r (ModuleBody.cfg r)) a d b)
    (names : Agrees m (scopes (.production .CaseBlock ts ρ xs)) (allParts a d b)) :
    Built r opts m path (.production .CaseBlock ts ρ xs) := by
  obtain ⟨cases,done⟩ := sharedScope (Ecma262.Runtime.ModuleCoverage.Switch.caseValid valid) names
  exact ⟨_,cases,(caseCompiled valid input).trans (step.trans done),names⟩


/-- The two groups of CaseClauses on either side of the optional
DefaultClause are checked independently, then concatenated in order. -/
def blockTest : Node → Bool
  | .production .CaseBlock _ _ [.terminal _,.terminal _] =>
    true
  | .production .CaseBlock _ _ [.terminal _,l@(.production .CaseClauses ..),.terminal _] =>
    clausesTest l
  | .production .CaseBlock _ _ [.terminal _,d@(.production .DefaultClause ..),.terminal _] =>
    defaultTest d
  | .production .CaseBlock _ _ [.terminal _,d@(.production .DefaultClause ..),r@(.production .CaseClauses ..),.terminal _] =>
    defaultTest d && clausesTest r
  | .production .CaseBlock _ _ [.terminal _,l@(.production .CaseClauses ..),d@(.production .DefaultClause ..),.terminal _] =>
    clausesTest l && defaultTest d
  | .production .CaseBlock _ _ [.terminal _,l@(.production .CaseClauses ..),d@(.production .DefaultClause ..),r@(.production .CaseClauses ..),.terminal _] =>
    clausesTest l && defaultTest d && clausesTest r
  | _ => false

theorem assembleBlock (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n x) (supply : Operands.Supply r opts n)
    (ready : Prepared r opts m x) (test : blockTest x = true) (path : List Nat) : Built r opts m path x := by
  unfold blockTest at test
  split at test
  · have valid := checked ok pos
    apply join valid (.word (.word .done)) [] none [] rfl
    exact ⟨⟨.same {},rfl,rfl,rfl⟩,by simp [Clean,allParts]⟩
  · have valid := checked ok pos
    obtain ⟨cs,a,l⟩ := clauses ok (pos.child (.tail _ (.head _))).position supply
      (ready.child (by decide) (.tail _ (.head _))) test (1::path)
    apply join valid (.word (.call a (.word .done))) cs none [] rfl
    simp only [allParts,List.map_nil,Option.toList_none,List.append_nil]
    exact l.normal
  · have valid := checked ok pos
    obtain ⟨p,d,m⟩ := fallback ok (pos.child (.tail _ (.head _))).position
      (ready.child (by decide) (.tail _ (.head _))) test (1::path)
    exact join valid (.word (.call d (.word .done))) [] (some p) [] rfl m.normal
  · have valid := checked ok pos
    obtain ⟨t0,t1⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨p,d,m⟩ := fallback ok (pos.child (.tail _ (.head _))).position
      (ready.child (by decide) (.tail _ (.head _))) t0 (1::path)
    obtain ⟨cs,b,u⟩ := clauses ok (pos.child (.tail _ (.tail _ (.head _)))).position supply
      (ready.child (by decide) (.tail _ (.tail _ (.head _)))) t1 (2::path)
    exact join valid (.word (.call d (.call b (.word .done)))) [] (some p) cs rfl
      (m.append u).normal
  · have valid := checked ok pos
    obtain ⟨t0,t1⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨cs,a,l⟩ := clauses ok (pos.child (.tail _ (.head _))).position supply
      (ready.child (by decide) (.tail _ (.head _))) t0 (1::path)
    obtain ⟨p,d,m⟩ := fallback ok (pos.child (.tail _ (.tail _ (.head _)))).position
      (ready.child (by decide) (.tail _ (.tail _ (.head _)))) t1 (2::path)
    apply join valid (.word (.call a (.call d (.word .done)))) cs (some p) [] rfl
    simp only [allParts,List.map_nil,List.append_nil]
    exact (l.append m).normal
  · have valid := checked ok pos
    simp only [Bool.and_eq_true] at test
    obtain ⟨⟨t0,t1⟩,t2⟩ := test
    obtain ⟨cs,a,l⟩ := clauses ok (pos.child (.tail _ (.head _))).position supply
      (ready.child (by decide) (.tail _ (.head _))) t0 (1::path)
    obtain ⟨p,d,m⟩ := fallback ok (pos.child (.tail _ (.tail _ (.head _)))).position
      (ready.child (by decide) (.tail _ (.tail _ (.head _)))) t1 (2::path)
    obtain ⟨ds,b,u⟩ := clauses ok (pos.child (.tail _ (.tail _ (.tail _ (.head _))))).position supply
      (ready.child (by decide) (.tail _ (.tail _ (.tail _ (.head _))))) t2 (3::path)
    exact join valid (.word (.call a (.call d (.call b (.word .done)))))
      cs (some p) ds rfl ((l.append m).append u).normal
  · contradiction

def switchTest : Node → Bool
  | .production .SwitchStatement _ _ [.terminal _,.terminal _,.production .Expression ..,.terminal _,
      b@(.production .CaseBlock ..)] => blockTest b
  | _ => false

theorem switch (ok : Accepted .module (sourceFeatures r opts) src n)
    (supply : Operands.Supply r opts n) (pos : Within n x)
    (ready : Prepared r opts m x) (test : switchTest x = true) :
    Code r opts m (.production .Statement ts ρ [.production .BreakableStatement us σ [x]]) := by
  unfold switchTest at test
  split at test
  · rename_i vs τ kw lp es β ys rp ws υ zs
    intro path
    obtain ⟨e,good⟩ := Branches.guard ok (pos.child (.tail _ (.tail _ (.head _)))).position
      supply (2::0::0::path)
    obtain ⟨ps,cases,done,names⟩ := assembleBlock ok
      (pos.child (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).position supply
      (ready.child (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) test (4::0::0::path)
    obtain ⟨l,scope,_,v⟩ := names.1
    let out := StatementAudit.Switch.result r (ModuleBody.cfg r) e ps cases
    have exp : While.Exported l.normal.variables out.variables := While.from_filter (s := ScriptBody.list ps) v
    refine ⟨out,l.normal.variables,?_,?_,exp,exp.clean rfl rfl,⟨fun _ => rfl,names.flags.1⟩,rfl⟩
    · rw [compile_wrapper (by decide),compile_wrapper (by decide)]
      exact (StatementAudit.Switch.compiled (by decide) (Switch.checked ok pos)
        (.word (.word (.call good (.word (.call done .done))))) (.inl ⟨_,_,rfl⟩)).trans rfl
    · have inner : scopes (.production .SwitchStatement vs τ
          [.terminal kw,.terminal lp,.production .Expression es β ys,.terminal rp,
            .production .CaseBlock ws υ zs]) = .ok (.same {variables := l.normal.variables}) := by
        change (do return Scopes.same {variables := (← scopes _).normal.variables} : Declarations.Result) = _
        rw [scope]; rfl
      unfold namesOnly
      change (do return Scopes.same (← scopes _).normal.onlyVars : Declarations.Result) = _
      erw [inner]; rfl
  · contradiction

end Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions.Clauses
