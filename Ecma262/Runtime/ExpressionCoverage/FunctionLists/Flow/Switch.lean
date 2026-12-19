module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Permits
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Switch.Block
public import Ecma262.Runtime.StatementAudit.Switch

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Switch
open Grammar ScriptSyntax LoopAudit Declarations
open StaticSeries (Site)
open StatementAudit.Blocks (Normal lex vars)

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {offer : Node → Bool} {ctx : Context} {root x y z : Node} {ts us vs ws kw lp rp sep semi : Grammar.Stream}
  {ρ σ τ υ : Env} {xs ys zs : List Node} {path : List Nat} {tail allow : Bool}
  {r : Realm} {opts : Options} {cfg : Config} {ps : List ScriptBody} {p q : ScriptBody}
  {k j : NT}

/-- Evaluate the discriminant outside the one lexical environment shared
by all clauses. Neither it nor any selector is in tail position. The
switch consumes bare breaks and propagates free continues and var names. -/
theorem branchInner {ext : Bool} (s : ParameterOperands.Supply ctx root) (checked : StaticSeries.Checked root)
    (added : Offered ctx root offer)
    (permitted : ext = true → Permits ctx root)
    (pos : Within root x) (v : Valid ctx x) (yes : test offer ext x = true)
    (ih : ∀ y ∈ branches x, Within root y → Valid ctx y → ∀ path tail, Part ctx allow y path tail)
    (path : List Nat) (tail : Bool) : Branch ctx allow x path tail := by
  unfold test at yes
  split at yes
  · rename_i ts ρ us σ vs τ kw lp ws υ xs rp span env ys
    let block := Node.production .CaseBlock span env ys
    let parts := [Node.terminal kw,.terminal lp,.production .Expression ws υ xs,.terminal rp,block]
    let sw := Node.production .SwitchStatement vs τ parts
    have site : Site ctx root (.production .Statement ts ρ [.production .BreakableStatement us σ [sw]]) :=
      ⟨s,pos,v⟩
    have here := down (down site (by decide) (.head _)) (by decide) (.head _)
    have children : Supply (Nested ctx root allow) sw := ih
    obtain ⟨distinct,ok⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨e,good⟩ := Jumps.expression s
      (here.here.child (.tail _ (.tail _ (.head _))))
      (down here (by decide) (.tail _ (.tail _ (.head _)))).valid (2::0::0::path) false
    obtain ⟨ps,cases,done,names⟩ := assembleBlock
      (down here (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) checked added
      (children.down rfl (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
        (blockApproval permitted (.inr rfl) (here.here.child
          (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).position distinct) ok (4::0::0::path) tail
    obtain ⟨l,scope,_,vars⟩ := names.1
    let out := StatementAudit.Switch.result ctx.realm ctx.cfg e ps cases
    refine ⟨out,?_,⟨l.normal.variables,?_,vars⟩,rfl,rfl,rfl,?_,fun off => ⟨rfl,names.flags.1 off⟩⟩
    · rw [StatementAudit.compile_wrapper (by decide),StatementAudit.compile_wrapper (by decide)]
      exact (compiled (tail := tail) (by decide) rfl
        (.word (.word (.skip rfl good (.word (.pass rfl done .done))))) (.inl ⟨_,_,rfl⟩)).trans rfl
    · have inner : scopes sw = .ok (.same {variables := l.normal.variables}) := by
        change (do return Scopes.same {variables := (← scopes _).normal.variables} : Declarations.Result) = _
        rw [scope]; rfl
      change only (scopes sw) = _
      rw [inner]; rfl
    · simp only [out,StatementAudit.Switch.result,blockVars,List.filter_filter,Bool.and_self]
  · contradiction

theorem branch {ext : Bool} (s : ParameterOperands.Supply ctx root) (checked : StaticSeries.Checked root)
    (added : Offered ctx root offer)
    (permitted : ext = true → Permits ctx root)
    (pos : Within root x) (v : Valid ctx x) (yes : test offer ext x = true)
    (ih : ∀ y ∈ branches x, Within root y → Valid ctx y → ∀ path tail, Branch ctx allow y path tail)
    (path : List Nat) (tail : Bool) : Branch ctx allow x path tail := by
  exact branchInner s checked added permitted pos v yes
    (fun y m atY ok i t => fromBranch (ih y m atY ok i t)) path tail

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Switch
