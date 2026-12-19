module

public import Ecma262.Runtime.Statement
public import Ecma262.Runtime.LiteralTypes

@[expose] public section

namespace Ecma262.Runtime

structure BindingPatternCode where
  names : List JSString
  «initialize» : InitializePattern
  containsExpression : Bool

structure AssignmentPatternCode where
  assign : Value → Program Unit

/-- A DestructuringAssignmentTarget that is an expression keeps its
evaluation and the name that NamedEvaluation of a default receives. -/
inductive PatternTarget where
  | bindingName (name : JSString)
  | binding (p : BindingPatternCode)
  | expression (eval : Evaluation) (assignedName : Option JSString)
  | assignment (p : AssignmentPatternCode)

def PatternTarget.names : PatternTarget → List JSString
  | .bindingName n => [n]
  | .binding p => p.names
  | _ => []

def PatternTarget.containsExpression : PatternTarget → Bool
  | .binding p => p.containsExpression
  | _ => false

def PatternTarget.assignedName : PatternTarget → Option JSString
  | .bindingName n => some n
  | .expression _ name => name
  | _ => none

structure PatternElement where
  target : PatternTarget
  init : Option AssignmentRhs := none

def PatternElement.containsExpression (e : PatternElement) :=
  e.init.isSome || e.target.containsExpression

structure PatternProperty where
  name : LiteralName
  element : PatternElement

structure PatternEntry where
  holes : Nat
  element : PatternElement

end Ecma262.Runtime
