module

public import Ecma262.Runtime.ExpressionCoverage.Arrow.Module.Parameters
public import Ecma262.Runtime.ExpressionCoverage.Arrow.Parameters

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Arrow
open Grammar SourceCode AnnexC StrictMode ScriptSyntax ParameterAudit
open LegacyAudit (Pass)
open StatementAudit.Hoistable (operands id_same)

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {r : Realm} {opts : Options} {cfg : Config} {src : Source} {n x y : Node}
    {nt : NT} {f : Frame} {path : List Nat} {features : Features}

open ArrowAudit
variable {k : NT} {head params body : Node} {addr : List Nat}

private theorem formal_module (ok : Accepted .module (sourceFeatures r opts) src n)
    (strict : cfg.strict = true) (mod : cfg.moduleGoal = true)
    (layout : Layout .ArrowFormalParameters f) (pos : Within n (f.node .ArrowFormalParameters))
    (names : Pass (boundNames (f.node .ArrowFormalParameters)))
    (more : operands r opts cfg path (f.node .ArrowFormalParameters)) :
    inputs r opts cfg path (f.node .ArrowFormalParameters) := by
  cases layout with
  | parens _ unique _ =>
    cases unique with
    | unique params =>
      exact ⟨trivial,⟨ModuleParameters.for_layout ok strict mod params (by decide)
        (pos.trans ⟨[1,0],rfl⟩) names more.2.1.1,trivial⟩,trivial,trivial⟩

private theorem names_module (checked : checkFunction cfg x = .ok ())
    (form : Shape k x head params body) : Pass (boundNames head) := by
  rw [form.static,sequence_ok] at checked
  have h := checked.1
  unfold checkParameters at h
  cases eq : boundNames head with
  | ok => exact ⟨_,rfl⟩
  | error =>
    rw [eq] at h
    cases d : hasUseStrictDirective body <;> cases s : SourceCode.simpleParameters head <;>
      rw [d,s] at h <;> contradiction

/-- Parameter checks are inherited from the actual module positions.
The async cover's leading keyword is outside its formal parameters. -/
theorem header_module (ok : Accepted .module (sourceFeatures r opts) src n)
    (found : occurrence n addr = some x) (strict : cfg.strict = true) (mod : cfg.moduleGoal = true)
    (checked : checkFunction cfg x = .ok ()) (form : Shape k x head params body)
    (more : operands r opts (inner cfg body) (0::path) head) :
    inputs r opts (inner cfg body) (0::path) head := by
  have bound := names_module checked form
  have pos : Within n x := ⟨_,found⟩
  have on : (inner cfg body).strict = true := by simp [inner,strict]
  have goal : (inner cfg body).moduleGoal = true := mod
  cases form with
  | ordinary list _ _ _ =>
    cases list with
    | arrow formals =>
      exact ⟨formal_module ok on goal formals (pos.trans ⟨[0,0],rfl⟩) bound more.1,trivial⟩
    | direct id =>
      exact ⟨ModuleParameters.identifier (f := id) ok on goal
        (pos.trans ⟨[0,0],rfl⟩) bound,trivial⟩
  | direct list _ _ _ _ =>
    cases list with
    | asyncId id =>
      exact ⟨ModuleParameters.identifier (f := id) ok on goal
        (pos.trans ⟨[1,0],rfl⟩) bound,trivial⟩
  | covered formals _ _ _ _ =>
    exact ⟨trivial,formal_module ok on goal formals
      (pos.trans ⟨[0,1],rfl⟩) bound more.2.1,trivial⟩

end Ecma262.Runtime.ExpressionCoverage.Arrow
