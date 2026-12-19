module

public import Ecma262.Runtime.ExpressionCoverage.Directive.Arrow.Paths
public import Ecma262.Runtime.ExpressionCoverage.Directive.Base

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Directive.Arrows
open Grammar SourceCode AnnexC StrictMode ArrowAudit
open ParameterAudit (Frame)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {ctx : Context} {k : NT} {x n head params b : Node} {src : Source}
    {path addr : List Nat} {ts l u : Grammar.Stream}
    {ρ : Env} {f : Frame} {cfg : Config} {async : Bool}

/-- With a directive, the requested configuration and the source
configuration induce the same strict parameter checks. Otherwise use
the ordinary non-strict binding argument. -/
theorem header (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x) (loose : ctx.cfg.strict = false)
    (mod : ctx.cfg.moduleGoal = false) (checked : checkFunction ctx.cfg x = .ok ())
    (form : Shape k x head params b)
    (more : StatementAudit.Hoistable.operands ctx.realm ctx.opts (inner ctx.cfg b) (0::path) head) :
    ParameterAudit.inputs ctx.realm ctx.opts (inner ctx.cfg b) (0::path) head := by
  cases directive : hasUseStrictDirective b with
  | false => exact Weak.Arrows.header_no_directive ok found loose mod checked form directive more
  | true =>
    obtain ⟨actual,query⟩ := Classes.mode_at found (scriptIsStrict n) false
    let real := {ctx.cfg with strict := actual}
    have same : inner ctx.cfg b = inner real b := by simp [inner,real,directive]
    rw [same] at more ⊢
    have passed : checkFunction real x = .ok () := by
      rw [form.static] at checked ⊢
      simp only [checkParameters,directive,Bool.or_true] at checked ⊢
      exact checked
    exact Arrow.header (cfg := real) ok found query mod passed form more

theorem fresh_head (valid : Valid ctx x) (form : Shape k x head params b)
    (fresh : hasUseStrictDirective b = false) : Valid ctx head := by
  have flags := Bool.or_eq_false_iff.mp (form.strictMode.2.trans fresh)
  have noMode : mode ctx.cfg.strict x = ctx.cfg.strict := by
    cases form <;> cases ctx.cfg.strict <;> rfl
  refine valid.child (ParameterOperands.Arrows.head_layout form).1 ?_
  intro rest
  simp [noMode,childStrict,flags.1,flags.2]

private theorem strict_operands {j : NT}
    (s : Supply ctx x) (valid : Valid ctx x) (layout : ParameterAudit.Layout j f)
    (seen : Enters x (f.node j)) (path : List Nat) :
    StatementAudit.Hoistable.operands ctx.realm ctx.opts (Classes.strict ctx).cfg path (f.node j) := by
  have p : Input (Classes.strict ctx) j (f.node j) := input s valid seen rfl
  exact ParameterOperands.layout (innerSupply s seen) layout ⟨[],rfl⟩ p.valid path

theorem parameters (s : Supply ctx x) (valid : Valid ctx x)
    (form : Shape k x head params b) (path : List Nat) :
    StatementAudit.Hoistable.operands ctx.realm ctx.opts (inner ctx.cfg b) (0::path) head := by
  cases directive : hasUseStrictDirective b with
  | false =>
    have eq : inner ctx.cfg b = ctx.cfg := by simp [inner,directive]
    rw [eq]
    have v := fresh_head valid form directive
    obtain ⟨mem,_,_,h,rfl⟩ := ParameterOperands.Arrows.head_layout form
    exact ParameterOperands.layout s.toSupply h (child mem).position v (0::path)
  | true =>
    have eq : inner ctx.cfg b = (Classes.strict ctx).cfg := by simp [inner,directive,Classes.strict]
    rw [eq]
    have seen : Enters x params := parameters_path form directive
    cases form with
    | ordinary layout _ _ _ | direct layout _ _ _ _ =>
      exact strict_operands s valid layout seen (0::path)
    | covered layout _ _ _ _ =>
      exact ⟨trivial,strict_operands s valid layout seen (1::0::path),trivial⟩

end Ecma262.Runtime.ExpressionCoverage.Directive.Arrows
