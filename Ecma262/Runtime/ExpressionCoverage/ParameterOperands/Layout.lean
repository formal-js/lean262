module

public import Ecma262.Runtime.ExpressionCoverage.ParameterOperands.Base

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.ParameterOperands
open Grammar ParameterAudit StatementAudit.Hoistable

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {ctx : Context} {top : Node} {nt : NT} {f : Frame}

/-- Walk the generated parameter layout, including the supplemental
arrow heads and setter grammar. Positions descend in source order,
while the compiler prepends the child index to its enclosing path.
Identifier checks belong to the surrounding parameter algorithm. -/
theorem layout (h : Supply ctx top) (layout : Layout nt f)
    (loc : Within top (f.node nt)) (valid : Valid ctx (f.node nt)) (path : List Nat) :
    operands ctx.realm ctx.opts ctx.cfg path (f.node nt) := by
  induction layout generalizing path with
  | empty => exact True.intro
  | formal elem =>
    cases elem with
    | named => exact ⟨⟨⟨trivial,trivial⟩,trivial⟩,trivial⟩
    | defaultName id init =>
      have elem := child valid (by decide) (.head _)
      have single := child elem (by decide) (.head _)
      have value := child single (by decide) (.tail _ (.head _))
      exact ⟨⟨⟨trivial,initializer h (f := init) (loc.trans ⟨[0,0,1],rfl⟩)
        value (1::0::0::path),trivial⟩,trivial⟩,trivial⟩
    | pattern p =>
      have elem := child valid (by decide) (.head _)
      exact ⟨⟨pattern h (f := p) (loc.trans ⟨[0,0],rfl⟩)
        (child elem (by decide) (.head _)) (0::0::path),trivial⟩,trivial⟩
    | defaultPattern p init =>
      have elem := child valid (by decide) (.head _)
      exact ⟨⟨pattern h (f := p) (loc.trans ⟨[0,0],rfl⟩)
          (child elem (by decide) (.head _)) (0::0::path),
        initializer h (f := init) (loc.trans ⟨[0,1],rfl⟩)
          (child elem (by decide) (.tail _ (.head _))) (1::0::path),trivial⟩,trivial⟩
  | rest binding =>
    cases binding with
    | named => exact ⟨⟨trivial,trivial,trivial⟩,trivial⟩
    | pattern p _ =>
      have rest := child valid (by decide) (.head _)
      exact ⟨⟨trivial,pattern h (f := p) (loc.trans ⟨[0,1],rfl⟩)
        (child rest (by decide) (.tail _ (.head _))) (1::0::path),trivial⟩,trivial⟩
  | first _ ih | onlyRest _ ih | plain _ ih | unique _ ih | setter _ ih | arrow _ ih =>
    exact ⟨ih (loc.trans ⟨[0],rfl⟩) (child valid (by decide) (.head _)) (0::path),trivial⟩
  | trailing _ _ ih =>
    exact ⟨ih (loc.trans ⟨[0],rfl⟩) (child valid (by decide) (.head _)) (0::path),trivial,trivial⟩
  | more _ _ _ first last | withRest _ _ _ first last =>
    exact ⟨first (loc.trans ⟨[0],rfl⟩) (child valid (by decide) (.head _)) (0::path),trivial,
      last (loc.trans ⟨[2],rfl⟩) (child valid (by decide) (.tail _ (.tail _ (.head _)))) (2::path),trivial⟩
  | parens _ _ _ ih =>
    exact ⟨trivial,ih (loc.trans ⟨[1],rfl⟩)
      (child valid (by decide) (.tail _ (.head _))) (1::path),trivial,trivial⟩
  | asyncHead _ _ ih =>
    exact ⟨trivial,ih (loc.trans ⟨[1],rfl⟩)
      (valid.child (.tail _ (.head _)) (by intro rest; cases ctx.cfg.strict <;> rfl)) (1::path),trivial⟩
  | direct | asyncId => exact ⟨trivial,trivial⟩

end Ecma262.Runtime.ExpressionCoverage.ParameterOperands
