module

public import Ecma262.Runtime.EvalCoverage.Translation

@[expose] public section

namespace Ecma262.Runtime.EvalCoverage
open Grammar SourceCode StrictMode AnnexC ScriptSyntax
open ExpressionCoverage ExpressionCoverage.FunctionLists
open ExpressionCoverage.FunctionLists.Nested (Site)
open LegacyAudit (Pass)
open StatementAudit.Hoistable (operands)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {ctx : ExpressionCoverage.Context} {x y n : Node} {k : NT} {src : Source}
  {d : Option EvalContext} {r : Realm} {opts : Options} {path : List Nat}
  {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node}
open DynamicAudit
variable {direct strict : Bool} {loc : EvalLocation}

/-- Given the actual caller context, accepted nonempty source reaches
EvalDeclarationInstantiation and evaluation. The continuation is an
equality of programs, so all heap effects and abrupt outcomes survive. -/
theorem continuation (ok : Accepted (evalEntry direct strict loc) (sourceFeatures r opts) src n)
    (nonempty : n.children.isEmpty = false) :
    ∃ code, afterScript r opts (direct && strict) direct loc n =
      evalScript r n code ((direct && strict) || scriptIsStrict n) direct opts.legacyCatchVar := by
  obtain ⟨body,code,t⟩ := translated ok nonempty
  have mode := (eval_mode direct strict loc (sourceFeatures r opts) n).2
  change EvalTranslation r opts ((evalEntry direct strict loc).origin.initial n) n body code at t
  rw [mode] at t
  have same : evalEntry direct (direct && strict) loc = evalEntry direct strict loc := by
    cases direct <;> rfl
  refine ⟨code.denote r,?_⟩
  simp only [afterScript,t.nonempty,Bool.false_eq_true,ite_false,checkSource,same,ok.errors,
    t.labelled,ite_true,t.translated,t.checked,t.legacy]
  rfl

/-- Compilation permission and the caller's environment are observed
in order. No success assumption is needed for any translation stage. -/
theorem perform {δ : Dispatch} {h mid permitted here : Heap} {v : Value} {text : JSString}
    (obtained : Runs δ h (codeForEval v) mid (.ok (some text)))
    (allowed : Runs δ mid (δ.host.ensureCompile (evalRequest r v text direct)) permitted (.ok ()))
    (located : Runs δ permitted (evalLocation direct) here (.ok loc))
    (ok : Accepted (evalEntry direct strict loc) (sourceFeatures r opts)
      (UTF16.stringToCodePoints text) n) :
    if n.children.isEmpty then Runs δ h (performEval r v (direct && strict) direct opts) here (.ok .undefined)
    else ∃ code, ∀ h' result, Runs δ here
      (evalScript r n code ((direct && strict) || scriptIsStrict n) direct opts.legacyCatchVar) h' result →
      Runs δ h (performEval r v (direct && strict) direct opts) h' result := by
  have parse : Runs δ here (parseGoal {annexB := r.browser,strict := direct && strict}
      .Script [] text) here (.ok n) := by
    have run := parse_success (δ := δ) (h := here) ok.parsed ok.patterns rfl
    cases direct <;> exact run
  split
  · rename_i empty
    apply eval_steps obtained allowed located parse
    rw [eval_empty empty]
    exact .done
  · rename_i nonempty
    obtain ⟨code,eq⟩ := continuation ok (Bool.eq_false_iff.mpr nonempty)
    refine ⟨code,fun _ _ run => eval_steps obtained allowed located parse ?_⟩
    rw [eq]; exact run

end Ecma262.Runtime.EvalCoverage
