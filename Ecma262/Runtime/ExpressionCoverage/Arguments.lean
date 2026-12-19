module

public import Ecma262.Runtime.ExpressionCoverage.Arguments.Grammar

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Arguments
open Grammar ArgumentAudit LoopAudit ScriptSyntax

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {ctx : Context} {k : NT} {x : Node} {path : List Nat}

def Ready (ctx : Context) (x : Node) : Prop :=
  ∀ y, Operand x y → Input ctx .AssignmentExpression y → Typed ctx y

/-- The function used by ArgumentAudit is specified only on the actual
elements. Both compilation and expression metadata are required at each
element's own reversed path with tail position disabled. -/
theorem outputs (shape : Form ctx x path) (more : Ready ctx x) :
    ∃ args f, Layout x path args ∧ Inputs ctx args ∧
      Compiles ctx.realm ctx.opts ctx.cfg f args ∧
      ∀ a ∈ args, Metadata ctx a.tree (f a) := by
  obtain ⟨args,layout,ins⟩ := shape
  have selected (a : Element) : ∃ e : Syntax.Expr, a ∈ args →
      translateAt ctx.realm ctx.opts ctx.cfg a.tree a.path false = .ok (.expr e) ∧
      Metadata ctx a.tree e := by
    by_cases mem : a ∈ args
    · have typed := more _ ⟨path,args,a,layout,mem,rfl⟩ (ins a mem)
      obtain ⟨e,compiled,metadata⟩ := typed a.path false
      exact ⟨e,fun _ => ⟨compiled,metadata⟩⟩
    · exact ⟨{code := .literal .undefined},fun contra => False.elim (mem contra)⟩
  obtain ⟨f,h⟩ := Classical.skolem.mp selected
  exact ⟨args,f,layout,ins,fun a m => (h a m).1,fun a m => (h a m).2⟩

theorem translated (shape : Form ctx x path) (more : Ready ctx x) (tail : Bool) :
    ∃ args f, Layout x path args ∧ Inputs ctx args ∧
      Compiles ctx.realm ctx.opts ctx.cfg f args ∧
      compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.part (.arguments (args.map (item f)))) := by
  obtain ⟨args,f,layout,inputs,definitions,_⟩ := outputs shape more
  exact ⟨args,f,layout,inputs,definitions,layout.translate definitions tail⟩

theorem of_form (shape : ∀ path, Form ctx x path) (more : Ready ctx x) : ArgsReady ctx x := by
  intro path
  obtain ⟨_,_,_,_,_,result⟩ := translated (shape path) more false
  exact ⟨_,result⟩

/-- Both parentheses, an optional trailing comma and all four list
productions are accounted for by the retained, refined argument tree. -/
theorem ready (input : Input ctx .Arguments x)
    (more : ∀ y, Operand x y → Input ctx .AssignmentExpression y → Typed ctx y) :
    ArgsReady ctx x :=
  of_form (form input) more

theorem listReady (input : Input ctx .ArgumentList x) (more : Ready ctx x) : ArgsReady ctx x := by
  obtain ⟨_,_,_,rfl⟩ := input.shape
  exact of_form (listForm input) more

end Ecma262.Runtime.ExpressionCoverage.Arguments
