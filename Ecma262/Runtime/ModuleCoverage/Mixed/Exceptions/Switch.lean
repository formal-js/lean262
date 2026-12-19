module

public import Ecma262.Runtime.ModuleCoverage.Mixed
public import Ecma262.Runtime.ModuleCoverage.Switch

@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions
open Grammar Declarations ScriptSyntax SourceCode LoopAudit
open ExpressionCoverage (Within)
open StatementAudit (namesOnly compile_wrapper)
open StatementAudit.Blocks (Normal lex vars legacy result)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {src : Source} {n x y z : Node} {c : Config}
    {k : NT} {ts us vs ws kw lp rp colon sep semi : Grammar.Stream} {ρ σ τ υ : Env}
    {xs ys zs : List Node} {path : List Nat} {close : Bool} {ps : List ScriptBody} {b : ScriptBody}


/-- The existing switch audit delivers a checked CaseBlock, including
both halves around default. Preserve its var exports for any enclosing
statement list. A bare break terminates at this switch. -/
theorem switch (ok : Accepted .module (sourceFeatures r opts) src n)
    (supply : Operands.Supply r opts n) (pos : Within n x)
    (test : Switch.switchTest x = true) :
    While.Code r opts close (.production .Statement ts ρ [.production .BreakableStatement us σ [x]]) := by
  unfold Switch.switchTest at test
  split at test
  · rename_i vs τ kw lp es β ys rp ws υ zs
    intro path
    obtain ⟨e,good⟩ := Branches.guard ok (pos.child (.tail _ (.tail _ (.head _)))).position
      supply (2::0::0::path)
    obtain ⟨ps,cases,done,names⟩ := Switch.assembleBlock ok
      (pos.child (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).position supply test (4::0::0::path)
    obtain ⟨l,scope,_,v⟩ := names.1
    let out := StatementAudit.Switch.result r (ModuleBody.cfg r) e ps cases
    have exp : While.Exported l.normal.variables out.variables := While.from_filter (s := ScriptBody.list ps) v
    refine ⟨out,l.normal.variables,?_,?_,exp,exp.clean rfl rfl,fun _ => ⟨rfl,names.flags.1⟩⟩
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

end Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions
