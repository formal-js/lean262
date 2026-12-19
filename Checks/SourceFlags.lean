import Checks.AsyncDynamic
import Ecma262.Runtime.FunctionExecution

namespace Checks.SourceFlags
open Ecma262 Ecma262.Runtime Ecma262.Grammar

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def body (cfg : Config) : Parse cfg .FunctionBody [.off .Yield,.off .Await] [] := by
  refine Derivation.call (part := []) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact Derivation.call (part := []) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.skip .done) rfl .done

/-- Function code in strict direct eval can have an active Module Record,
even though the source itself was parsed with the Script goal. -/
def slots (m : ModuleId) (scope : EnvId) (moduleGoal : Bool) : FunctionSlots :=
  let cfg : Config := {strict := true,moduleGoal}
  {sourceFlags := .ofConfig cfg, sourceText := UTF16.stringToCodePoints (lit "function f(await){}"),
   params := root (AsyncDynamic.awaitParam cfg false),code := root (body cfg),
   strict := true,thisMode := .strict,scope,privateEnv := none,origin := some (.module m)}

theorem eval_in_module (r : Realm) (m : ModuleId) (scope : EnvId) :
    compileFunction r (slots m scope false) {} =
      .ok ⟨[.mk (lit "await") none false],{run := emptyStatement}⟩ := by rfl

theorem module_source (r : Realm) (m : ModuleId) (scope : EnvId) :
    compileFunction r (slots m scope true) {} = .error .syntaxError := by rfl

theorem active_record_independent (r : Realm) (s : FunctionSlots) (opts : ScriptSyntax.Options)
    (origin : Option ScriptOrModule) :
    compileFunction r {s with origin} opts = compileFunction r s opts := by rfl

theorem source_flags (r : Realm) (cfg : Config) (s : FunctionSlots) :
    let effective := FunctionSlots.config {s with sourceFlags := .ofConfig cfg} r
    effective.moduleGoal = cfg.moduleGoal ∧ effective.annexB = (r.browser || cfg.annexB) ∧
      effective.strict = s.strict := ⟨rfl,rfl,rfl⟩

end Checks.SourceFlags
