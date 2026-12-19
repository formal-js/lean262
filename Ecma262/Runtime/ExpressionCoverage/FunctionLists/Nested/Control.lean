module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested.Compiler

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested
open Grammar SourceCode AnnexC StrictMode ScriptSyntax LoopAudit
open StatementAudit
open LegacyAudit (Pass)
open Flow (Aligned AtMode outer)
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000
variable {ctx : Context} {x y n root : Node} {f : ParameterAudit.Frame} {path : List Nat}
  {entry : Entry} {src : Source} {d : Hoistable.Form}

/-- Preserve the original domain. For blocks with additional declarations,
check their inner bodies separately and transfer the two scope projections. -/
def control (x : Node) :=
  Flow.treeWith true false x || (Flow.treeUsing eligible true false x && checked x)

theorem branch {ts : Stream} {ρ : Env} {xs : List Node}
    (s : Directive.Supply ctx root) (p : Site ctx root)
    (loc : Within root (.production .Statement ts ρ xs))
    (v : Valid ctx (.production .Statement ts ρ xs))
    (yes : control (.production .Statement ts ρ xs) = true) (path : List Nat) (tail : Bool) :
    Flow.Branch ctx false (.production .Statement ts ρ xs) path tail := by
  rcases Bool.or_eq_true_iff.mp yes with old|extra
  · exact Flow.compileWith s.toSupply (lexical p) (fun _ => p.cert.toPermits) loc v old path tail
  obtain ⟨pass,all⟩ := Bool.and_eq_true_iff.mp extra
  have sub := p.down loc
  have supply := supply_down s loc
  have added : Flow.Offered ctx (.production .Statement ts ρ xs) eligible := by
    intro y pos valid tag test
    have recurse : Induction y := fun _ _ _ supply source input yes => item supply source input yes
    exact (inBlock (supply_down supply pos) (sub.down pos) valid (inList tag test) (at_decl pos all test) recurse).2
  have functions : Flow.Web.Functions ctx (.production .Statement ts ρ xs) eligible := functionArm supply sub all (fun _ _ _ supply source input yes => item supply source input yes)
  have forIn : Flow.ForInOf.Annex.Extra ctx (.production .Statement ts ρ xs) eligible := initializedBody supply sub all (fun _ _ _ supply source input yes => item supply source input yes)
  exact Flow.compileUsing added functions forIn supply.toSupply (lexical sub) (fun _ => sub.cert.toPermits)
    (.self _) v pass path tail

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested
