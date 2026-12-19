module

public import Ecma262.Runtime.ExpressionCoverage.ObjectMethods.Module
public import Ecma262.Runtime.ExpressionCoverage.Classes.Static

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Weak
open Grammar SourceCode StrictMode AnnexC MethodDefinitionAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {k : MethodDefinitionAudit.Kind} {p : Parts} {x n core : Node}
    {features : Features} {src : Source}

private theorem generator (g : GeneratorDefinition) (anon : g.binding = none)
    (unique : g.params.symbol = some .UniqueFormalParameters) (a b : Bool) :
    g.valid a = g.valid b := by
  have forced (s : Bool) : GeneratorDefinition.requiresUniqueParameters s g.params = true := by
    simp [GeneratorDefinition.requiresUniqueParameters,unique]
  cases a <;> cases b <;> cases h : hasUseStrictDirective g.body <;>
    simp only [GeneratorDefinition.valid,forced,h,anon,Bool.true_or,Bool.false_or,
      Bool.false_eq_true,ite_true,ite_false]

private theorem generatorCheck (shape : Layout k core p) (gen : k.standard = none)
    (a b : Bool) : validGenerator a core = validGenerator b core := by
  have same := generator (p.generator k) rfl
    (by cases k <;> first | contradiction | rfl) a b
  unfold validGenerator
  rw [shape.extract gen]
  change (do
    unless ← (p.generator k).valid a do return false
    (p.generator k).validBody : ModuleResult Bool) = (do
    unless ← (p.generator k).valid b do return false
    (p.generator k).validBody : ModuleResult Bool)
  rw [same]

/-- The method-local early check has the same result in every enclosing
mode. UniqueFormalParameters enforces uniqueness even in non-strict
generators. BindingIdentifier restrictions are a separate traversal. -/
theorem method_check (shape : Layout k core p) (a b : Config) :
    checkFunction a core = checkFunction b core := by
  rw [shape.check,shape.check]
  cases k
  case generator | asyncGenerator =>
    unfold checks
    rw [generatorCheck shape rfl a.strict b.strict]
  case getter => rfl
  all_goals simp only [checks,methodChecks,checkParameters,Bool.true_or]

theorem method_checked (ok : Accepted .script features src n) (pos : Within n core)
    (shape : Layout k core p) (cfg : Config) : checkFunction cfg core = .ok () := by
  obtain ⟨_,found⟩ := pos
  obtain ⟨strict,query⟩ := Classes.mode_at found (scriptIsStrict n) false
  have pass := Arrow.outside ok found query
  rw [method_check shape cfg {Entry.script.config features with strict}]
  cases shape <;> exact pass

end Ecma262.Runtime.ExpressionCoverage.Weak
