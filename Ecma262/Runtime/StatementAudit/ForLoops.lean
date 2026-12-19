module

public import Ecma262.Runtime.StatementAudit.ForLoops.Classic
public import Ecma262.Runtime.StatementAudit.ForLoops.Annex

@[expose] public section

namespace Ecma262.Runtime.StatementAudit.ForLoops
open Grammar SourceCode ScriptSyntax LoopAudit
open ForOfAudit (Mode Lhs)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r : Realm} {opts : Options} {c cfg : Config} {ts us : Grammar.Stream}
  {ρ σ : Env} {xs ys : List Node} {k nt : NT} {x y n : Node} {s : Site}
  {path : List Nat} {ps : List Piece} {p : Piece} {ss : List Slot} {legacy : Bool}

/-- At either loop site, support reduces to the child translations,
name equations and target classification in `Item`. Loop checks come from
the accepted Script at the actual inherited strictness. Break, continue,
using and lexical declarations do not escape the loop. -/
theorem local_of_ready (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .ForStatement ∨ k = .ForInOfStatement)
    (ready : Ready r opts n y s k) : Local r opts (config r (base r) n) y s := by
  obtain ⟨ts,ρ,xs,h⟩ := req.production
  have origin := req.original
  have valid := checked ok req kind
  apply apply_supported req (by rcases kind with rfl|rfl <;> decide)
  unfold Ready at ready
  rw [h] at ready valid origin ⊢
  rcases kind with rfl|rfl
  · exact supportClassic origin valid ready
  · exact supportEnumeration origin valid ready

end Ecma262.Runtime.StatementAudit.ForLoops
