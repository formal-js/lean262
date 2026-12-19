module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions.Annex.Checks
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.ForInOf.Annex
public import Ecma262.Runtime.ExpressionCoverage.Classes.Static
public import Ecma262.Runtime.StatementAudit.Accepted

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow
open Grammar ScriptSyntax LoopAudit FunctionBody Declarations
open StatementAudit.Blocks (Normal lex vars result legacy)
open StatementAudit.Conditional (one two)
open Iteration (after)
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {ctx : Context} {root x y : Node} {ts us vs ws a b kw lp rp sep it br dk semi : Grammar.Stream}
  {ρ σ τ υ α β φ κ : Env} {xs ys zs ls rs : List Node} {path : List Nat} {tail allow inner : Bool}
  {r : Realm} {opts : Options} {cfg : Config} {ps : List ScriptBody} {p q : ScriptBody}
  {k j : NT} {test : Syntax.Expr}

open SourceCode AnnexC StrictMode

structure Permits (ctx : Context) (root : Node) : Prop where
  catches : Exceptions.Annex.Checked ctx root
  withBody : ∀ {ts ρ xs}, Within root (.production .WithStatement ts ρ xs) →
    accepted ctx.realm ctx.opts ctx.cfg (.production .WithStatement ts ρ xs) = .ok ()
  initialized : ∀ {ts ρ xs}, Within root (.production .ForInOfStatement ts ρ xs) →
    ForInOf.Annex.header ts ρ xs = true → ForInOf.Annex.enabled ctx = true

  blocks : ∀ {k ts ρ xs}, (k = NT.Block ∨ k = NT.CaseBlock) →
    Within root (.production k ts ρ xs) → Blocks.Authorized ctx.realm ctx.cfg (.production k ts ρ xs)

  conditional : ∀ {ts ρ xs}, Within root (.production .IfStatement ts ρ xs) →
    (StatementErrors.direct (.production .IfStatement ts ρ xs) .FunctionDeclaration).isSome = true →
    (ctx.cfg.strict || !ctx.cfg.annexB || ctx.cfg.moduleGoal) = false ∧
      accepted ctx.realm ctx.opts ctx.cfg (.production .IfStatement ts ρ xs) = .ok ()

theorem blockApproval {ext : Bool} (p : ext = true → Permits ctx root)
    (kind : k = .Block ∨ k = .CaseBlock) (loc : Within root (.production k ts ρ xs))
    (yes : (Blocks.distinct (.production k ts ρ xs) || ext) = true) :
    Blocks.Authorized ctx.realm ctx.cfg (.production k ts ρ xs) := by
  rcases Bool.or_eq_true_iff.mp yes with ordinary|on
  · exact Blocks.distinct_authorized ordinary
  · exact (p on).blocks kind loc


end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow
