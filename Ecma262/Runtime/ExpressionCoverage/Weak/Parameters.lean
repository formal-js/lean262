module

public import Ecma262.Runtime.ExpressionCoverage.Weak.Identifier
public import Ecma262.Runtime.ExpressionCoverage.Arrow.Module.Parameters
public import Ecma262.Runtime.ExpressionCoverage.Classes.Static

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Weak
open Grammar SourceCode AnnexC StrictMode ScriptSyntax ParameterAudit
open LegacyAudit (Pass)
open StatementAudit.Hoistable (operands id_same)

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {r : Realm} {opts : Options} {cfg : Config} {src : Source} {n x y : Node}
    {nt : NT} {f : Frame} {path : List Nat} {features : Features}

/-- A loose context may demand a translation of an identifier whose
actual source occurrence was checked in strict mode. -/
theorem identifier_input (ok : Accepted .script (sourceFeatures r opts) src n)
    (strict : cfg.strict = false) (mod : cfg.moduleGoal = false)
    (pos : Within n (f.node .BindingIdentifier))
    (bound : Pass (boundNames (f.node .BindingIdentifier))) :
    inputs r opts cfg path (f.node .BindingIdentifier) := by
  obtain ⟨address,found⟩ := pos
  obtain ⟨mode,q⟩ := Classes.mode_at found (scriptIsStrict n) false
  have check := (StatementAudit.local_checked ok found q).1
  change (if validIdentifier (false || mode) false (f.node .BindingIdentifier)
    then .ok () else .error .syntaxError : ModuleResult Unit) = .ok () at check
  split at check <;> try contradiction
  rename_i accepted
  have valid := identifier (s := false) (by exact Bool.false_le _) accepted
  obtain ⟨_,names⟩ := bound
  obtain ⟨id,rfl,dec⟩ := id_same ok.parsed found rfl names
  exact ⟨id,names,DeclarationAudit.compile_id (by rw [strict,mod];exact valid)
    (by rw [strict,mod];exact valid) dec⟩

theorem for_layout (ok : Accepted .script (sourceFeatures r opts) src n)
    (strict : cfg.strict = false) (mod : cfg.moduleGoal = false) (layout : Layout nt f)
    (part : nt ∈ [NT.FormalParameters,.FormalParameterList,.FormalParameter,.FunctionRestParameter])
    (pos : Within n (f.node nt)) (names : Pass (boundNames (f.node nt)))
    (more : operands r opts cfg path (f.node nt)) :
    inputs r opts cfg path (f.node nt) :=
  ModuleParameters.layout_inputs (fun pos pass => identifier_input ok strict mod pos pass)
    layout part pos names more

end Ecma262.Runtime.ExpressionCoverage.Weak
