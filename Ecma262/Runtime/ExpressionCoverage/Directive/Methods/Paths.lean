module

public import Ecma262.Runtime.ExpressionCoverage.ParameterOperands.Methods

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Directive
open Grammar SourceCode StrictMode AnnexC MethodDefinitionAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {ctx : Context} {k : MethodDefinitionAudit.Kind} {x n core : Node}
    {p : Parts} {src : Source} {addr path : List Nat}

/-- The keyword and name precede the formal parameters, and
the async and generator forms use an extra grammar wrapper. An
arrow-head pending flag has no effect on either position. -/
theorem method_parameter_path (d : Definition k x core p) (actual : k ≠ .getter) :
    occurrence x (k.path k.paramsIndex) = some (p.params k) ∧
      ∀ outer pending, atPath outer x (k.path k.paramsIndex) pending =
        some (outer || hasUseStrictDirective (p.code k)) := by
  constructor
  · cases d <;> rename_i nest shape <;> cases shape <;> first | contradiction | rfl
  intro outer pending
  have found := d.parameter_mode {strict := outer} actual
  change atPath outer x (k.path k.paramsIndex) = _ at found
  calc
    _ = atPath outer x (k.path k.paramsIndex) := by
      cases d <;> rename_i nest shape <;> cases shape <;>
        first | contradiction | cases pending <;> rfl
    _ = _ := found
    _ = _ := by rw [Bool.or_comm]; rfl

theorem method_code_path (d : Definition k x core p) :
    occurrence x (k.path k.codeIndex) = some (p.code k) ∧
      ∀ outer pending, atPath outer x (k.path k.codeIndex) pending =
        some (outer || hasUseStrictDirective (p.code k)) := by
  constructor
  · cases d <;> rename_i nest shape <;> cases shape <;> first | contradiction | rfl
  intro outer pending
  calc
    _ = atPath outer x (k.path k.codeIndex) := by
      cases d <;> rename_i nest shape <;> cases shape <;>
        first | contradiction | cases pending <;> rfl
    _ = _ := d.code_mode {strict := outer}
    _ = _ := by rw [Bool.or_comm]; rfl

/-- A method directive makes the inner configuration independent of the
outer mode. Obtain the parameter checks at the site's actual strictness,
then transport only the parameter compilation to the identical inner mode. -/
theorem method_header (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x) (mod : ctx.cfg.moduleGoal = false)
    (d : Definition k x core p) (ops : Operands k p)
    (directive : hasUseStrictDirective (p.code k) = true)
    (more : StatementAudit.Hoistable.operands ctx.realm ctx.opts
      (p.inner ctx.cfg k) path (p.params k)) :
    ParameterAudit.inputs ctx.realm ctx.opts (p.inner ctx.cfg k) path (p.params k) := by
  obtain ⟨strict,query⟩ := Classes.mode_at found (scriptIsStrict n) false
  let actual := {ctx.cfg with strict}
  have same : p.inner actual k = p.inner ctx.cfg k := by simp [actual,Parts.inner,directive]
  have pos := ObjectMethods.core_position ⟨_,found⟩ d
  have pass := Weak.method_checked ok pos d.layout actual
  rw [← same] at more ⊢
  exact ObjectMethods.header ok found query mod d ops pass more

end Ecma262.Runtime.ExpressionCoverage.Directive
