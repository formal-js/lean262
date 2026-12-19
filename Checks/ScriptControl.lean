import Checks.ASI
import Ecma262.Runtime.Script

namespace Checks.ScriptControl
open Ecma262 Ecma262.Runtime Ecma262.Grammar Checks.ASI

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- Raw source, no semicolon, through lexing, ASI, translation, and the
debugging hook. No global declarations, so no environment effects. -/
theorem debugger_source (r : Realm) (δ : Dispatch) (id : Nat) (h : Heap)
    (disabled : δ.host.debugAction = .done (.normal none)) :
    ∃ tree body, TextDerivation {} .Script [] debuggerToken.text tree ∧
      ScriptSyntax.translatedScript r {} {} tree = .ok body ∧
      Runs δ h (scriptEvaluation r id (body.denote r)) h (.ok (.normal (some .undefined))) := by
  refine ⟨_,_,.asi SourceCheck.source_to_script,rfl,?_⟩
  refine .step .contexts (.step .replaceContexts (.step (.debugAction (h' := {h with contexts := scriptContext r id :: h.contexts}) (out := .normal none) ?_) ?_))
  · rw [disabled]
    exact .done
  exact .step .replaceContexts .done

def loopBody (label : JSString) : ScriptBody :=
  ScriptSyntax.loopBody (.doWhile (.continue (some label)) (.literal (.boolean false))) []

/-- A continue naming the outer label of a chain still tests the inner
loop's condition. Leaving the target unrecognized would propagate continue. -/
theorem chained_continue (r : Realm) (δ : Dispatch) (h : Heap) :
    Runs δ h ((((loopBody (lit "a")).withLabel (lit "b")).withLabel (lit "a")).run r)
      h (.ok (.normal (some .undefined))) := by
  exact .loop (.stop .done) .done

theorem chained_break (label : JSString) (v : Option Value) :
    (({code := .done (.breakLoop v (some label))} : ScriptBody).withLabel label).run r =
      .done (.normal v) := by
  simp [ScriptBody.withLabel,ScriptBody.withLabels,ScriptBody.run,IR.Stmt.denote,IR.Labelled.denote,
    labelled,bind,Program.bind,Program.done,pure]

end Checks.ScriptControl
