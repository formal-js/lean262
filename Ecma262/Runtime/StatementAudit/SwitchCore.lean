module

public import Ecma262.Runtime.StatementAudit.SwitchCore.Blocks

@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Switch
open Grammar ScriptSyntax SourceCode
open ExpressionCoverage.Script (Supply)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {opts : Options} {n y : Node} {s : Site}

/-- The discriminant and every case selector come from actual licensed
expressions. Every reachable break has its target established by the
enclosing source checks. No assumptions about clause termination are made. -/
theorem ready_core (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .SwitchStatement) (clean : Supply r opts n)
    (test : simpleTree s.tree = true) : Ready r opts n y s .SwitchStatement := by
  refine fun _ => ⟨?_,?_⟩
  · intro path ts ρ xs v
    exact Bodies.expression_with ok clean v.found v.inherited v.original rfl
  intro path ts ρ xs v z pos child d p origin found same clear
  obtain ⟨_,_,_,k,_,sym⟩ := p.location
  cases chosen p (clause_item v.trace d p test) sym with
  | simple kind =>
    apply simpleItem p sym kind origin
    obtain ⟨_,_,_,leaf⟩ := p.actual sym
    rw [leaf] at origin found same ⊢
    exact Bodies.simple_children_with ok clean found same origin kind
  | jump eq => subst k; exact breakItem ok req v.trace d p sym origin
  | variableItem eq => subst k; exact variablePart ok clean p sym found same origin clear
  | lexicalItem eq item => subst k; exact lexicalPart ok clean p sym found same origin clear item
  | blockItem eq good => subst k; exact blockPart ok clean p sym found same origin good clear

/-- All CaseBlock rows, including default in any position, with shared
lexical names, var hoisting and the compiler's actual break handling. -/
theorem local_core (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .SwitchStatement) (clean : Supply r opts n)
    (test : simpleTree s.tree = true) :
    Local r opts (config r (base r) n) y s :=
  local_of_ready ok req rfl (ready_core ok req clean test)

end Ecma262.Runtime.StatementAudit.Switch
