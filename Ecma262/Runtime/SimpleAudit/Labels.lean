module

public import Ecma262.Runtime.SimpleAudit.Grammar

@[expose] public section

namespace Ecma262.Runtime.SimpleAudit
open Grammar

def jumpExit (cont : Bool) : Exit := if cont then .cont else .brk

def legalNesting (ctx : Labels.Context) (cont labelled : Bool) : Bool :=
  ctx.inIteration || (!cont && (labelled || ctx.inSwitch))

def target (arg : Option Node) := arg.bind identifierStringValue

def legalTarget (ctx : Labels.Context) (cont : Bool) (arg : Option Node) : Bool :=
  (target arg).all fun n => (if cont then ctx.iterations else ctx.labels).contains n

variable {cont : Bool} {ctx : Labels.Context} {ρ : Env} {tree : Node} {arg : Option Node}

theorem jump_target (layout : Layout (.exit (jumpExit cont)) ρ tree arg) :
    tree.children.find? (·.symbol == some .LabelIdentifier) = arg := by
  cases layout with
  | short => rfl
  | long _ _ tag _ =>
    cases cont <;> change Node.symbol _ = some .LabelIdentifier at tag <;>
      simp only [Node.children,List.find?,tag] <;> rfl

theorem leaf (layout : Layout (.exit (jumpExit cont)) ρ tree arg) (check : Labels.Check) :
    Labels.inspect check tree ctx = Labels.jump check ctx cont tree := by
  cases layout <;> cases cont <;> rfl

theorem nesting (layout : Layout (.exit (jumpExit cont)) ρ tree arg) :
    Labels.inspect .nesting tree ctx = !(legalNesting ctx cont arg.isSome) := by
  rw [leaf layout,Labels.jump,jump_target layout]
  cases arg <;> cases cont <;> cases ctx <;>
    simp [legalNesting,Bool.not_or]

theorem syntax_check (layout : Layout (.exit (jumpExit cont)) ρ tree arg) (cfg : Config) :
    Labels.inspect (.syntax cfg) tree ctx =
      arg.any (fun node => !validIdentifier (cfg.strict || cfg.moduleGoal) cfg.moduleGoal node) := by
  rw [leaf layout,Labels.jump,jump_target layout]
  rfl

theorem references (layout : Layout (.exit (jumpExit cont)) ρ tree arg) :
    Labels.inspect .breaks tree ctx = (!cont && !legalTarget ctx cont arg) ∧
    Labels.inspect .continues tree ctx = (cont && !legalTarget ctx cont arg) ∧
    Labels.inspect .duplicates tree ctx = false := by
  simp only [leaf layout,Labels.jump,jump_target layout]
  cases arg with
  | none => cases cont <;> exact ⟨rfl,rfl,trivial⟩
  | some n =>
    cases cont <;> cases found : identifierStringValue n <;>
      simp [legalTarget,target,found]

/-- A named continue still requires iteration nesting. A named break
checks its label set but need not be inside a loop or switch. -/
theorem labelled (layout : Layout (.exit (jumpExit cont)) ρ tree (some child))
    (name : identifierStringValue child = some n) :
    Labels.inspect .nesting tree ctx = (cont && !ctx.inIteration) ∧
    Labels.inspect .breaks tree ctx = (!cont && !ctx.labels.contains n) ∧
    Labels.inspect .continues tree ctx = (cont && !ctx.iterations.contains n) := by
  rw [nesting layout,(references layout).1,(references layout).2.1]
  cases cont <;> simp [legalNesting,legalTarget,target,name]

theorem bare (layout : Layout (.exit (jumpExit cont)) ρ tree none) :
    Labels.inspect .nesting tree ctx = (!ctx.inIteration && (cont || !ctx.inSwitch)) ∧
    Labels.inspect .breaks tree ctx = false ∧ Labels.inspect .continues tree ctx = false := by
  rw [nesting layout,(references layout).1,(references layout).2.1]
  cases cont <;> simp [legalNesting,legalTarget,target,Bool.not_or]

end Ecma262.Runtime.SimpleAudit
