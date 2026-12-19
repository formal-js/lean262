module

public import Ecma262.Runtime.ExpressionCoverage.Arrays.Grammar
public import Ecma262.Runtime.ArrayLiteralAudit

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Arrays
open Grammar ScriptSyntax LoopAudit
open ArrayLiteralAudit (OperandSite Slot Layout Compiles element elementCode elements_denote
  expression evaluate)
open ArgumentAudit (translateAt)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {x : Node} {path : List Nat}

/-- The element compiler runs at each operand's own reversed path,
with no tail position, even for the last spread before the closing bracket. -/
theorem outputs (shape : Form ctx x path) (ready : Ready ctx x) :
    ∃ slots f, Layout x path slots ∧ Inputs ctx slots ∧
      Compiles ctx.realm ctx.opts ctx.cfg f slots ∧
      ∀ s, Occurs s slots → Metadata ctx s.tree (f s) := by
  obtain ⟨slots,layout,inputs⟩ := shape
  have selected (s : OperandSite) : ∃ e : Syntax.Expr, Occurs s slots →
      translateAt ctx.realm ctx.opts ctx.cfg s.tree s.path false = .ok (.expr e) ∧
      Metadata ctx s.tree e := by
    by_cases hit : Occurs s slots
    · obtain ⟨e,code,md⟩ := ready _ ⟨path,slots,s,layout,hit,rfl⟩ (inputs s hit) s.path false
      exact ⟨e,fun _ => ⟨code,md⟩⟩
    · -- Total extension off the domain. No slot in this layout can use it.
      exact ⟨expression [],fun bad => False.elim (hit bad)⟩
  obtain ⟨f,result⟩ := Classical.skolem.mp selected
  refine ⟨slots,f,layout,inputs,?_,fun s hit => (result s hit).2⟩
  intro slot mem
  cases slot with
  | holes => trivial
  | single s => exact (result s (.inl mem)).1
  | spread s => exact (result s (.inr mem)).1

theorem translated (p : Input ctx .ArrayLiteral x) (ready : Ready ctx x)
    (path : List Nat) (tail : Bool) :
    ∃ slots f, Layout x path slots ∧ Inputs ctx slots ∧
      Compiles ctx.realm ctx.opts ctx.cfg f slots ∧
      compile ctx.realm ctx.opts x path ctx.cfg tail =
        .ok (.expr (expression (slots.map (elementCode f)))) ∧
      Metadata ctx x (expression (slots.map (elementCode f))) := by
  obtain ⟨slots,f,layout,inputs,code,_⟩ := outputs (form p path) ready
  refine ⟨slots,f,layout,inputs,code,layout.translate code tail,?_⟩
  cases layout <;> exact ⟨rfl,rfl,rfl⟩

theorem typed (p : Input ctx .ArrayLiteral x) (ready : Ready ctx x) : Typed ctx x := by
  intro path tail
  obtain ⟨_,_,_,_,_,code,md⟩ := translated p ready path tail
  exact ⟨_,code,md⟩

/-- Relate the result to the actual allocation and ordered element
accumulation, including abrupt completion during spread iteration. -/
theorem execution (p : Input ctx .ArrayLiteral x) (ready : Ready ctx x)
    (path : List Nat) (tail : Bool) :
    ∃ slots f e, Layout x path slots ∧ Inputs ctx slots ∧
      Compiles ctx.realm ctx.opts ctx.cfg f slots ∧
      compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.expr e) ∧ Metadata ctx x e ∧
      ∀ δ, ReferenceRecords.run δ (evalValue ctx.realm (e.eval ctx.realm)) =
        evaluate δ ctx.realm (slots.map (element ctx.realm f)) := by
  obtain ⟨slots,f,layout,inputs,defs,code,md⟩ := translated p ready path tail
  exact ⟨slots,f,_,layout,inputs,defs,code,md,fun _ => by
    rw [ArrayLiteralAudit.run_expression,elements_denote]⟩

end Ecma262.Runtime.ExpressionCoverage.Arrays
