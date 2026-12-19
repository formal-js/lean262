module

public import Ecma262.Runtime.StrictMode.Static
public import Ecma262.Runtime.StrictMode.Properties

@[expose] public section

namespace Ecma262.Runtime.AnnexC
open Grammar Grammar.SourceCode

/-- Annex C collects strict-mode rules from several clauses. The static
checks are inherited at each occurrence, even for syntax that precedes
a directive. The corresponding evaluation results for references, this,
eval frames and arguments are proved in Execution and Properties. -/
theorem strict_source {entry : Entry} {features : Features} {source : Source}
    {root node : Node} {path : List Nat} (accepted : Accepted entry features source root)
    (strict : entry.origin.initial root = true) (found : occurrence root path = some node) :
    Checked (entry.config features) features node := by
  apply accepted_at accepted found
  unfold isStrict
  rw [strict]
  exact inherited found false

theorem module_at {features : Features} {source : Source} {root node : Node} {path : List Nat}
    (accepted : Accepted .module features source root)
    (found : occurrence root path = some node) :
    Checked (Entry.module.config features) features node :=
  strict_source accepted rfl found

theorem direct_eval_at {features : Features} {source : Source} {root node : Node} {path : List Nat}
    {ctx : EvalContext} (accepted : Accepted (.eval (some ctx)) features source root)
    (caller : ctx.callerStrict = true) (found : occurrence root path = some node) :
    Checked ((Entry.eval (some ctx)).config features) features node :=
  strict_source accepted (by simp [Entry.origin,StrictOrigin.initial,caller]) found

theorem indirect_eval (tree : Node) (caller : Bool) :
    (StrictOrigin.eval false caller).initial tree = hasUseStrictDirective tree := rfl

/-- The prohibition on the two string EscapeSequence alternatives also
constrains extra host syntax. LegacyOctalEscapeSequence itself can occur
under a different parent in the web-compatible regular expression grammar. -/
theorem extension_escape {origin : StrictOrigin} {root : Node} {cfg : Config}
    {path : List Nat} {ts span : Stream} {ρ env : Env} {children : List Node} {kind : NT}
    (valid : Conformance.strictChecks origin cfg root)
    (strict : isStrict origin root path = some true)
    (found : occurrence root path =
      some (.production .EscapeSequence ts ρ [.production kind span env children])) :
    kind ≠ .LegacyOctalEscapeSequence ∧ kind ≠ .NonOctalDecimalEscapeSequence := by
  have atNode := checked_at (check := Conformance.strictNode cfg)
    (outer := origin.initial root) valid found strict
  constructor <;> intro eq <;> subst kind <;> contradiction

end Ecma262.Runtime.AnnexC
