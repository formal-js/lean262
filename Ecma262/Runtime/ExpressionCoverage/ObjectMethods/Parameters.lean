module

public import Ecma262.Runtime.ExpressionCoverage.ObjectMethods.Static

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.ObjectMethods
open Grammar SourceCode AnnexC StrictMode MethodDefinitionAudit LegacyAudit ScriptSyntax
open StatementAudit.Hoistable (Seen operands nested for_layout)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {ctx : Context} {k : MethodDefinitionAudit.Kind} {x n core : Node} {p : Parts}
    {cfg : Config} {src : Source} {strict : Bool} {addr path : List Nat} {r : Realm} {opts : Options}

private theorem generator_names {g : GeneratorDefinition}
    (anon : g.binding = none) (pass : g.valid strict = .ok true) :
    Pass (boundNames g.params) := by
  cases eq : boundNames g.params with
  | ok names => exact ⟨names,rfl⟩
  | error =>
    unfold GeneratorDefinition.valid at pass
    rw [anon,eq] at pass
    cases strict <;> cases yes : hasUseStrictDirective g.body <;>
      cases simple : GeneratorDefinition.simple g.params <;> rw [yes,simple] at pass <;> cases pass

theorem names (shape : Layout k core p) (actual : k ≠ .getter)
    (pass : checkFunction cfg core = .ok ()) : Pass (boundNames (p.params k)) := by
  rw [shape.check] at pass
  by_cases gen : k.standard = none
  · have test : (do unless ← validGenerator cfg.strict core do throw .syntaxError :
        ModuleResult Unit) = .ok () := by
      cases k <;> first | contradiction | exact pass
    have success : validGenerator cfg.strict core = .ok true := by
      cases v : validGenerator cfg.strict core with
      | error => rw [v] at test; contradiction
      | ok flag => cases flag <;> first | rfl | rw [v] at test; contradiction
    unfold validGenerator at success
    rw [shape.extract gen] at success
    change (do
      unless ← (p.generator k).valid cfg.strict do return false
      (p.generator k).validBody : ModuleResult Bool) = _ at success
    have valid : (p.generator k).valid cfg.strict = .ok true := by
      cases v : (p.generator k).valid cfg.strict with
      | error => rw [v] at success; contradiction
      | ok flag => cases flag <;> first | rfl | rw [v] at success; cases success
    exact generator_names rfl valid
  · have std : methodChecks cfg k p = .ok () := by
      cases k <;> first | contradiction | exact pass
    unfold methodChecks at std
    have first := ((sequence_ok _ _).mp std).1
    unfold checkParameters at first
    cases b : boundNames (p.params k) with
    | ok list => exact ⟨list,rfl⟩
    | error =>
      rw [b] at first
      cases d : hasUseStrictDirective (p.code k) <;>
        cases s : SourceCode.simpleParameters (p.params k) <;> rw [d,s] at first <;> contradiction

private theorem inner_params {nt : NT} {f : ParameterAudit.Frame}
    (ok : Accepted .script (sourceFeatures r opts) src n)
    (mod : cfg.moduleGoal = false) (layout : ParameterAudit.Layout nt f)
    (tag : nt = .UniqueFormalParameters ∨ nt = .PropertySetParameterList)
    (seen : Seen n (f.node nt) cfg.strict) (bound : Pass (boundNames (f.node nt)))
    (more : operands r opts cfg path (f.node nt)) :
    ParameterAudit.inputs r opts cfg path (f.node nt) := by
  rcases tag with rfl|rfl
  · cases layout with
    | unique params =>
      exact ⟨for_layout ok mod params (by decide)
        (nested seen (i := 0) rfl (by intro b rest; cases b <;> rfl)) bound more.1,trivial⟩
  · cases layout with
    | setter item =>
      exact ⟨for_layout ok mod item (by decide)
        (nested seen (i := 0) rfl (by intro b rest; cases b <;> rfl)) bound more.1,trivial⟩

/-- Every parameter occurrence is checked at its inherited script
strictness or at the method's own strictness when a directive is present. -/
theorem header (ok : Accepted .script (sourceFeatures r opts) src n)
    (found : occurrence n addr = some x)
    (query : atPath (scriptIsStrict n) n addr = some cfg.strict)
    (mod : cfg.moduleGoal = false)
    (d : Definition k x core p) (ops : Operands k p)
    (pass : checkFunction cfg core = .ok ())
    (more : operands r opts (p.inner cfg k) path (p.params k)) :
    ParameterAudit.inputs r opts (p.inner cfg k) path (p.params k) := by
  by_cases g : k = .getter
  · subst k
    cases d.layout
    trivial
  · exact inner_params ok mod ops.2 (by cases k <;> first | contradiction | decide)
      (parameter_site found query d g) (names d.layout g pass) more

end Ecma262.Runtime.ExpressionCoverage.ObjectMethods
