module

public import Ecma262.Runtime.ModuleCoverage.Switch.Clauses

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Switch
open Grammar SourceCode AnnexC ScriptSyntax ExportAudit
open ExpressionCoverage (Within)
open StatementAudit (Focus Site Origin Direct Items Order)
open StatementAudit.Switch (Inputs Clean allParts compiled web result)
open LoopAudit
open Grammar.Declarations

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {r : Realm} {opts : Options} {src : Source} {n x y z : Node} {c cfg : Config}
    {s : Site} {a : Article} {articles : List Article} {i : Nat} {path pos : List Nat}
    {k : NT} {ts us vs : Grammar.Stream} {ρ σ τ : Env} {xs ys : List Node}

theorem caseValid (valid : accepted r opts (ModuleBody.cfg r) (.production .CaseBlock ts ρ xs) = .ok ()) :
    Grammar.LegacyFunctions.validBlock (.production .CaseBlock ts ρ xs)
      (web r (ModuleBody.cfg r)) = .ok true := by
  simp only [accepted,validStatementNode,Node.symbol,web,ModuleBody.cfg,Bool.true_or,
    Bool.not_true,Bool.and_false,Bool.false_and] at valid ⊢
  cases h : Grammar.LegacyFunctions.validBlock (.production .CaseBlock ts ρ xs) false with
  | error => rw [h] at valid; cases valid
  | ok b => cases b <;> rw [h] at valid <;> first | rfl | cases valid

private theorem caseCompiled (valid : accepted r opts (ModuleBody.cfg r) (.production .CaseBlock ts ρ xs) = .ok ())
    (input : Inputs r opts (ModuleBody.cfg r) path 0 xs ps) :
    compile r opts (.production .CaseBlock ts ρ xs) path (ModuleBody.cfg r) false =
      switchPart (web r (ModuleBody.cfg r)) .CaseBlock ps := by
  have pass := caseValid valid
  unfold accepted at valid
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [valid]; whnf; arg 2
    change pieces r opts _ xs path (ModuleBody.cfg r) false
    rw [input.compiled _ rfl]
  change checkBlockNode (.production .CaseBlock ts ρ xs) (web r (ModuleBody.cfg r))
    (switchPart (web r (ModuleBody.cfg r)) .CaseBlock ps) = _
  unfold checkBlockNode
  rw [pass]


def Built (r : Realm) (opts : Options) (path : List Nat) (node : Node) :=
  ∃ ps cases, compile r opts node path (ModuleBody.cfg r) false =
    .ok (.caseBlock (ScriptBody.list ps) cases) ∧ Agrees (scopes node) ps

private theorem join (valid : accepted r opts (ModuleBody.cfg r) (.production .CaseBlock ts ρ xs) = .ok ())
    (input : Inputs r opts (ModuleBody.cfg r) path 0 xs ps)
    (a : Cases) (d : Option ScriptBody) (b : Cases)
    (step : switchPart (web r (ModuleBody.cfg r)) .CaseBlock ps = switchBlock (web r (ModuleBody.cfg r)) a d b)
    (names : Agrees (scopes (.production .CaseBlock ts ρ xs)) (allParts a d b)) :
    Built r opts path (.production .CaseBlock ts ρ xs) := by
  obtain ⟨cases,done⟩ := StatementAudit.Switch.block (caseValid valid) names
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
    (test : blockTest x = true) (path : List Nat) : Built r opts path x := by
  unfold blockTest at test
  split at test
  · have valid := checked ok pos
    apply join valid (.word (.word .done)) [] none [] rfl
    exact ⟨⟨.same {},rfl,rfl,rfl⟩,by simp [Clean,allParts]⟩
  · have valid := checked ok pos
    obtain ⟨cs,a,l⟩ := clauses ok (pos.child (.tail _ (.head _))).position supply test (1::path)
    apply join valid (.word (.call a (.word .done))) cs none [] rfl
    simp only [allParts,List.map_nil,Option.toList_none,List.append_nil]
    exact l.normal
  · have valid := checked ok pos
    obtain ⟨p,d,m⟩ := fallback ok (pos.child (.tail _ (.head _))).position supply test (1::path)
    exact join valid (.word (.call d (.word .done))) [] (some p) [] rfl m.normal
  · have valid := checked ok pos
    obtain ⟨t0,t1⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨p,d,m⟩ := fallback ok (pos.child (.tail _ (.head _))).position supply t0 (1::path)
    obtain ⟨cs,b,u⟩ := clauses ok (pos.child (.tail _ (.tail _ (.head _)))).position supply t1 (2::path)
    exact join valid (.word (.call d (.call b (.word .done)))) [] (some p) cs rfl
      (m.append u).normal
  · have valid := checked ok pos
    obtain ⟨t0,t1⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨cs,a,l⟩ := clauses ok (pos.child (.tail _ (.head _))).position supply t0 (1::path)
    obtain ⟨p,d,m⟩ := fallback ok (pos.child (.tail _ (.tail _ (.head _)))).position supply t1 (2::path)
    apply join valid (.word (.call a (.call d (.word .done)))) cs (some p) [] rfl
    simp only [allParts,List.map_nil,List.append_nil]
    exact (l.append m).normal
  · have valid := checked ok pos
    simp only [Bool.and_eq_true] at test
    obtain ⟨⟨t0,t1⟩,t2⟩ := test
    obtain ⟨cs,a,l⟩ := clauses ok (pos.child (.tail _ (.head _))).position supply t0 (1::path)
    obtain ⟨p,d,m⟩ := fallback ok (pos.child (.tail _ (.tail _ (.head _)))).position supply t1 (2::path)
    obtain ⟨ds,b,u⟩ := clauses ok (pos.child (.tail _ (.tail _ (.tail _ (.head _))))).position supply t2 (3::path)
    exact join valid (.word (.call a (.call d (.call b (.word .done)))))
      cs (some p) ds rfl ((l.append m).append u).normal
  · contradiction

end Ecma262.Runtime.ModuleCoverage.Switch
